import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberMixedRestriction
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization

/-! Pull a genuine interior simple waist back to the same fixed cofinite
reference of the original mixed cut chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedSource WP.V5.ReindexedCut
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)

/-- A primitive line in the actual core interior is distinct from every
signed deck translate of an actual original boundary axis. -/
theorem original_core_interior_axis_is_nonperipheral
    {Γ : SurfaceGroup} {k : ℕ} (B : BoundarySystem Γ k) (b : PSLAxis Γ)
    (hInside : range b.axis ⊆ interior (coreDomain (Deck Γ))) (i : Fin k) :
    ¬ pslConjugateOrInverse (B.axis i).deck b.deck := by
  rintro ⟨d,hd | hd⟩
  all_goals
    have hAxis : range b.axis = (fun z : ℍ => (d : PSL2) • z) '' range (B.axis i).axis := by
      first
      | exact (pslAxis_range_eq_of_deck_eq b (signedTranslatedPSLAxis (B.axis i) d false) hd).trans
          (signedTranslatedPSLAxis_range (B.axis i) d false)
      | exact (pslAxis_range_eq_of_deck_eq b (signedTranslatedPSLAxis (B.axis i) d true) hd).trans
          (signedTranslatedPSLAxis_range (B.axis i) d true)
    have hFront : (fun z : ℍ => (d : PSL2) • z) '' frontier (coreDomain (Deck Γ)) =
        frontier (coreDomain (Deck Γ)) := by
      let F : ℍ ≃ₜ ℍ := Homeomorph.smul (d : PSL2)
      exact (F.image_frontier _).trans (congrArg frontier (coreDomain_smul Γ d))
    have hb : b.axis 0 ∈ frontier (coreDomain (Deck Γ)) := hFront ▸
      image_mono (B.frontier i) (hAxis ▸ mem_range_self 0)
    exact Set.disjoint_left.mp disjoint_interior_frontier (hInside (mem_range_self 0)) hb

/-- An actual chamber waist not peripheral to any geodesic boundary has a
simple literal primitive inverse image in its fixed original reference. -/
theorem original_chamber_core_marking_pulls_back_simple_waist
    {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k : ℕ}
    {P : PeripheralSystem R.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking R Γ P Q B) (b : PSLAxis Γ)
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hInternal : ∀ j, ¬ pslConjugateOrInverse (B.axis j).deck b.deck) :
    ∃ c : PSLAxis R.val, c.deck = M.equivalence.symm b.deck ∧
      InjOn (projection R.val ∘ c.axis) (Ico 0 c.period) := by
  let r := M.equivalence.symm b.deck
  have hBNe : b.deck ≠ 1 := by
    intro h
    apply b.primitive 1 2 (by norm_num)
    simpa only [one_pow] using h.symm
  have hrNe : (r : PSL2) ≠ 1 := by
    intro h
    have he : r = 1 := Subtype.ext h
    apply hBNe
    simpa only [r,MulEquiv.apply_symm_apply,map_one] using congrArg M.equivalence he
  have hRPrimitive (c : Deck R.val) (m : ℕ) (hm : 2 ≤ m) (he : c^m = r) : False := by
    apply b.primitive (M.equivalence c) m hm
    simpa only [map_pow,r,MulEquiv.apply_symm_apply] using congrArg M.equivalence he
  have hAxial : IsAxial (r : PSL2) := by
    by_contra hN
    have hPar := (parabolic_iff_not_axial_of_deck R.val (r : PSL2) r.property hrNe).mpr hN
    obtain ⟨j,y,z,_,hz⟩ := (P.complete r).mp hPar
    let p : Deck R.val := y * P.generator j * y⁻¹
    have hPow : r = p^z := by
      rw [←show (MulAut.conj y) (P.generator j) = p from rfl,←map_zpow,MulAut.conj_apply]
      exact hz
    have hSigned : pslConjugateOrInverse (P.generator j) r := by
      rcases eq_or_inv_of_primitive_zpow p r (fun c m hm => hRPrimitive c m hm) z hPow with h | h
      · exact ⟨y,Or.inl h⟩
      · refine ⟨y,Or.inr ?_⟩
        rw [h]
        dsimp [p]
        group
    have hMap : pslConjugateOrInverse (M.equivalence (P.generator j)) b.deck := by
      have h := pslConjugateOrInverse_map M.equivalence hSigned
      rwa [show M.equivalence r = b.deck from M.equivalence.apply_symm_apply _] at h
    induction j using Fin.addCases with
    | left u =>
      have he := pslConjugate_trans (pslConjugate_symm (M.cusp_labels u)) hMap
      have hP : IsParabolicPSL (b.deck : PSL2) := by
        apply (Q.complete b.deck).mpr
        rcases he with ⟨d,h | h⟩
        · exact ⟨u,d,1,by norm_num,by simpa only [zpow_one] using h⟩
        · exact ⟨u,d,-1,by norm_num,by simpa only [zpow_neg_one] using h⟩
      exact ((parabolic_iff_not_axial_of_deck Γ _ b.deck.property (fun h => hBNe (Subtype.ext h))).mp hP)
        ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
    | right u => exact hInternal u (pslConjugate_trans (pslConjugate_symm (M.boundary_labels u)) hMap)
  have hF (d : Deck Γ) (z : ℍ) :
      M.plane.symm ((d : PSL2) • z) = (M.equivalence.symm d : PSL2) • M.plane.symm z := by
    apply M.plane.injective
    rw [M.plane.apply_symm_apply,M.equivariant,M.equivalence.apply_symm_apply,M.plane.apply_symm_apply]
  let A : Fin 1 → PSLAxis Γ := fun _ => b
  have hA : IsSimpleCut Γ A := ⟨fun _ => hb,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨C,hDeck,hSimple⟩ := exists_geometrically_transported_simple_axes Γ R.val A hA
    M.equivalence.symm M.plane.symm hF (fun _ => hAxial)
  exact ⟨C 0,hDeck 0,hSimple.1 0⟩

#print axioms original_core_interior_axis_is_nonperipheral
#print axioms original_chamber_core_marking_pulls_back_simple_waist

end WP.V5.BoundaryRelabelProposal
