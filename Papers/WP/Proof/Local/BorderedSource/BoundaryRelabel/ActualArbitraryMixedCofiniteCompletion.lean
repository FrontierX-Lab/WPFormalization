import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSinglePieceCofiniteCompletion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling

/-! Any original mixed profile, in its original order, occurs as the
actual retained principal chamber of a cofinite completion. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.ActualCutFibre WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

/-- The actual original mixed point occurs in a cofinite cut chamber,
using only geometric existence of the attached two-cusp pants. -/
theorem actual_arbitrary_mixed_has_cofinite_cut_chamber_of_two_cusp_pants
    (hPants : HasMarkedTwoCuspPants W)
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (m p : ℕ) (κ : Fin m → Classes.Primitive l.group)
        (_ : Injective κ)
        (_ : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (_ : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
        (_ : OrbitSurface.area l.group univ ≠ ⊤)
        (_ : Fin p ≃ ParabolicCuspClass l.group)
        (z : ℍ) (_ : z ∈ FiniteCut.cutOpen l.group (orderedCut l.group κ)),
        Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
          Deck (BorderedWP.markedImage rho) := by
  classical
  let Z : Set (Fin n) := {i | L i = 0}
  obtain ⟨a,ha⟩ : ∃ a : ℕ, Fintype.card Z = a := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, Fintype.card (Zᶜ : Set (Fin n)) = k := ⟨_,rfl⟩
  have hsum : a+k = n := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl Z)
    simpa only [Fintype.card_sum,Fintype.card_fin,ha,hk] using h
  subst n
  let ec : Fin a ≃ Z := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using ha.symm)
  let ep : Fin k ≃ (Zᶜ : Set (Fin (a+k))) := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hk.symm)
  let sigma : Equiv.Perm (Fin (a+k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr ec ep).trans (Equiv.Set.sumCompl Z))
  let x : PositiveLengths k := ⟨fun j => L (ep j).val,fun j =>
    lt_of_le_of_ne (rho.property.nonnegative (ep j).val) (Ne.symm (show L (ep j).val ≠ 0 from (ep j).property))⟩
  have hLen : L ∘ sigma = Fin.append (fun _ : Fin a => 0) x.val := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have he : sigma (Fin.castAdd k j) = (ec j).val := by simp [sigma]
      rw [Function.comp_apply,he,Fin.append_left]
      exact (ec j).property
    · intro j
      have he : sigma (Fin.natAdd a j) = (ep j).val := by simp [sigma]
      rw [Function.comp_apply,he,Fin.append_right]
  let P := (W.typeData g (a+k) st).referencePeripheral
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P sigma
  let ρ₀ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) x.val) :=
    ⟨(r.move P L rho).val,hLen ▸ (r.move P L rho).property⟩
  have hD : Deck (BorderedWP.markedImage ρ₀) = Deck (BorderedWP.markedImage rho) := by
    ext z
    change (∃ b, rho.val.hom (r.deck b) = z) ↔ (∃ b, rho.val.hom b = z)
    exact ⟨fun ⟨b,hb⟩ => ⟨r.deck b,hb⟩,fun ⟨b,hb⟩ =>
      ⟨r.deck.symm b,by rwa [r.deck.apply_symm_apply]⟩⟩
  obtain ⟨Γ,l,hDisc,hFree,κ,hi,hS,hD₀,hf,β,_,_,z,hz,_,hGroup⟩ :=
    actual_single_mixed_piece_cofinite_completion_rooted_of_two_cusp_pants W st x ρ₀ hPants
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  rw [hD] at hGroup
  exact ⟨Γ,l,hDisc,hFree,0+k,a+(k+k),κ,hi,hS,hD₀,hf,β,z,hz,hGroup⟩

include J in
/-- The same actual input representation, with its original boundary
order restored, occurs in a genuine cofinite principal chamber. -/
theorem actual_arbitrary_mixed_has_cofinite_cut_chamber
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (m p : ℕ) (κ : Fin m → Classes.Primitive l.group)
        (_ : Injective κ)
        (_ : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (_ : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
        (_ : OrbitSurface.area l.group univ ≠ ⊤)
        (_ : Fin p ≃ ParabolicCuspClass l.group)
        (z : ℍ) (_ : z ∈ FiniteCut.cutOpen l.group (orderedCut l.group κ)),
        Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
          Deck (BorderedWP.markedImage rho) :=
  actual_arbitrary_mixed_has_cofinite_cut_chamber_of_two_cusp_pants W
    (hasMarkedTwoCuspPants_of_classicalBorderedSlices W J) st rho

#print axioms actual_arbitrary_mixed_has_cofinite_cut_chamber

end WP.V5.BoundaryRelabelProposal
