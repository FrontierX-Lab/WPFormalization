import Papers.WP.Proof.Tight.JointTightDeveloped
import Papers.WP.Proof.Local.TightShortSimple
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance
import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic

/-! Geometric filling for a mixed-end marking. Equivariant plane homeomorphisms
transport the developing cover; a simple axial lift projects to a primitive simple
geodesic whenever its image is axial. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarkedCaps
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {Λ Δ : SurfaceGroup}

def Embedded (a : PSLAxis Λ) : Prop :=
  InjOn (fun t => projection Λ (a.axis t)) (Ico 0 a.period)

theorem pull {M : Cover Λ Δ} (x y : ℍ)
    (h : projection Δ (M.develop x) = projection Δ (M.develop y)) :
    projection Λ x = projection Λ y := by
  obtain ⟨g,hg⟩ := (projection_eq_iff Δ _ _).mp h
  obtain ⟨d,rfl⟩ := M.onto g
  have he : M.develop ((d : PSL2) • x) = M.develop y := (M.equivariant _ _).trans hg
  obtain ⟨k,_,hk⟩ := M.fibre _ _ he
  exact (projection_eq_iff Λ x y).mpr ⟨k * d, by rw [mul_smul]; exact hk⟩

set_option maxHeartbeats 1000000 in
-- The period is taken in the physical metric of the image surface.
theorem straighten (M : Cover Λ Δ) (a : PSLAxis Λ) (ha : Embedded a)
    (hA : IsAxial (M.deck a.deck : PSL2)) :
    ∃ A : PSLAxis Δ, A.deck = M.deck a.deck ∧ Embedded A := by
  let l := classicalLift (Deck Δ) Δ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Δ) Δ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Δ) Δ.property.2
  let γ := l.equivalence.symm (M.deck a.deck)
  have hγ : l.equivalence γ = M.deck a.deck := l.equivalence.apply_symm_apply _
  have hm : (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) = (M.deck a.deck : PSL2) :=
    (l.projects γ).trans (congrArg Subtype.val hγ)
  have ht := (isAxial_mk_iff _).mp (hm.symm ▸ hA)
  let F : C(unitInterval, ℍ) := ⟨fun t => M.develop (a.axis (t * a.period)),
    M.develop.continuous.comp (a.isometry.continuous.comp
      (continuous_subtype_val.mul continuous_const))⟩
  have he : F 1 = (γ : SL(2, ℝ)) • F 0 := by
    rw [← lift_action, hγ]
    change M.develop (a.axis ((1 : ℝ) * a.period)) =
      (M.deck a.deck : PSL2) • M.develop (a.axis ((0 : ℝ) * a.period))
    rw [← M.equivariant, a.translates, zero_mul, zero_add, one_mul]
  let f := SubgroupLoops.projectedLoop l.group F γ he
  have hf : f.Simple := by
    intro s hs t hT hst
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group (F s) (F t)).mp hst
    have hq : projection Δ (F s) = projection Δ (F t) := by
      apply (projection_eq_iff Δ _ _).mpr
      refine ⟨l.equivalence g, ?_⟩
      change (l.equivalence g : PSL2) • F s = F t
      rw [lift_action]
      exact hg
    have mem (u : unitInterval) (hu : u ∈ Ico 0 1) :
        u.val * a.period ∈ Ico 0 a.period :=
      ⟨mul_nonneg u.property.1 a.period_pos.le,mul_lt_of_lt_one_left a.period_pos hu.2⟩
    have h' := ha (mem s hs) (mem t hT) (pull (M := M) _ _ hq)
    exact Subtype.ext (mul_right_cancel₀ a.period_pos.ne' h')
  have hp := primitive_of_simple_hyperbolic_lift l.group f hf F (fun _ => rfl) γ he ht
  have hi := simple_hyperbolicAxis_injOn l.group f hf F (fun _ => rfl) γ he ht
  let A : PSLAxis Δ :=
    ⟨M.deck a.deck,hyperbolicAxis γ ht,isometry_hyperbolicAxis γ ht,
      translationLength γ,translationLength_pos γ ht,
      fun t => by rw [← hγ, lift_action]; exact hyperbolicAxis_translates γ ht t, by
        intro d n hn hpow
        apply hp (l.equivalence.symm d) n hn
        rw [← map_pow, hpow]⟩
  refine ⟨A,rfl,?_⟩
  intro s hs t hT hst
  apply hi hs hT
  obtain ⟨d,hd⟩ := (projection_eq_iff Δ _ _).mp hst
  apply (OrbitSurface.projection_eq_iff l.group _ _).mpr
  refine ⟨l.equivalence.symm d, ?_⟩
  change ((l.equivalence.symm d : l.group) : SL(2, ℝ)) • A.axis s = A.axis t
  rw [← lift_action, l.equivalence.apply_symm_apply]
  exact hd

theorem orient (A : PSLAxis Λ) (ha : Embedded A) (b : Deck Λ)
    (h : pslConjugateOrInverse A.deck b) :
    ∃ B : PSLAxis Λ, B.deck = b ∧ Embedded B := by
  obtain ⟨d, hd⟩ := h
  have hrel : ∃ e : Bool, (signedTranslatedPSLAxis A d e).deck = b := by
    rcases hd with hd|hd
    · exact ⟨false,hd.symm⟩
    exact ⟨true,hd.symm⟩
  obtain ⟨e,he⟩ := hrel
  refine ⟨signedTranslatedPSLAxis A d e,he,?_⟩
  let u := fun _ : Fin 1 => A
  have hs : IsSimpleCut Λ u := ⟨fun _ => ha, fun i j h => (h (Subsingleton.elim _ _)).elim⟩
  let a := signedTranslatedPSLAxis A d e
  intro s hs' t ht' hst
  obtain ⟨g,hg⟩ := (projection_eq_iff Λ (a.axis s) (a.axis t)).mp hst
  have hr : range a.axis = (fun x : ℍ => (d : PSL2) • x) '' range A.axis :=
    signedTranslatedPSLAxis_range A d e
  let L : LiftedWall Λ u := ⟨_,0,d,hr⟩
  let K : LiftedWall Λ u :=
    ⟨(fun x : ℍ => (g : PSL2) • x) '' range a.axis,0,g * d,by
      rw [hr,image_image,Subgroup.coe_mul]
      simp only [u,mul_smul]⟩
  have hLK : L = K := by
    by_contra hn
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Λ u hs hn)
      (show a.axis t ∈ L.val from mem_range_self _) ⟨_,mem_range_self s,hg⟩
  exact same_range_time a g (congrArg Subtype.val hLK) hs' ht' hg

variable {R S : CofiniteSurfaceGroup} {p n : ℕ}
  {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val p}
  {L : Fin n → ℝ} {K : Fin p → ℝ}
  (ρ : BorderedWP.MarkedRepresentation P L) (σ : BorderedWP.MarkedRepresentation Q K)

local notation "E" => markedReferenceDeckEquiv

theorem remark (M : Cover R.val S.val) (hd : IsLocalHomeomorph M.develop) :
    ∃ N : Cover (BorderedWP.markedImage ρ) (BorderedWP.markedImage σ),
      IsLocalHomeomorph N.develop ∧ ∀ d, N.deck (E ρ d) = E σ (M.deck d) := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  obtain ⟨G,_,hG⟩ := σ.property.marking
  have ha (d : Deck (BorderedWP.markedImage ρ)) (z : ℍ) : F.symm ((d : PSL2) • z) =
      ((E ρ).symm d : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    change (d : PSL2) • z = (E ρ ((E ρ).symm d) : PSL2) • z
    rw [MulEquiv.apply_symm_apply]
  let e := (E σ).toMonoidHom.comp (M.deck.comp (E ρ).symm.toMonoidHom)
  let H : C(ℍ,ℍ) := ⟨G ∘ M.develop ∘ F.symm,
    G.continuous.comp (M.develop.continuous.comp F.symm.continuous)⟩
  have he (d) : e (E ρ d) = E σ (M.deck d) := by
    simp only [e,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  refine ⟨⟨e,H,?_,?_,?_⟩,G.isLocalHomeomorph.comp (hd.comp F.symm.isLocalHomeomorph),he⟩
  · intro y
    obtain ⟨x,rfl⟩ := (E σ).surjective y
    obtain ⟨d,rfl⟩ := M.onto x
    exact ⟨_,he d⟩
  · intro d z
    change G (M.develop (F.symm ((d : PSL2) • z))) = _
    rw [ha,M.equivariant,hG]
    rfl
  intro z w h
  obtain ⟨k,hk,hkw⟩ := M.fibre (F.symm z) (F.symm w) (G.injective h)
  refine ⟨E ρ k, by rw [he,hk,map_one],?_⟩
  have hz := congrArg F hkw
  rw [hF,F.apply_symm_apply,F.apply_symm_apply] at hz
  exact hz

end WP.V5.GenuineChildCut.TightMarkedCaps
end
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarkedCaps
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)

local notation "E" => markedReferenceDeckEquiv
local notation "A₀" => BorderedWP.markedImage ρ

theorem primitive (a : Deck (A₀)) (h : ∀ d : Deck (A₀), ∀ n : ℕ, 2 ≤ n → d ^ n ≠ a)
    (b : Deck R.val) (hb : E ρ b = a) (d : Deck R.val) (m : ℕ)
    (hm : 2 ≤ m) : d ^ m ≠ b := by
  intro he
  exact h (E ρ d) m hm (by rw [← map_pow,he,hb])

theorem original_simple (a : PSLAxis (A₀)) (ha : Embedded a) (b : Deck R.val)
    (hb : E ρ b = a.deck) : TightWords.Simple P (referenceUnorientedWord b) := by
  by_cases hax : IsAxial (b : PSL2)
  · obtain ⟨F,_,hF⟩ := ρ.property.marking
    let e := E ρ
    have hact (d : Deck (A₀)) (z : ℍ) :
        F.symm ((d : PSL2) • z) = (e.symm d : PSL2) • F.symm z := by
      apply F.injective
      rw [F.apply_symm_apply,hF,F.apply_symm_apply]
      change (d : PSL2) • z = (e (e.symm d) : PSL2) • z
      rw [e.apply_symm_apply]
    let u := fun _ : Fin 1 => a
    have hu : IsSimpleCut (A₀) u := ⟨fun _ => ha, fun i j h =>
      (h (Subsingleton.elim _ _)).elim⟩
    have he : e.symm a.deck = b := e.symm_apply_eq.mpr hb.symm
    obtain ⟨c,hc,hs⟩ := exists_geometrically_transported_simple_axes (A₀) R.val u hu
      e.symm F.symm hact (fun i => by unfold u; rw [he]; exact hax)
    refine ⟨CuspAxisTest.cycle P ⟨c 0,hs.1 0⟩,?_⟩
    exact congrArg (referenceUnorientedWord (R := R)) ((hc 0).trans he)
  have hp := primitive ρ _ a.primitive b hb
  have hn : (b : PSL2) ≠ 1 := fun h =>
    hp 1 2 le_rfl (by rw [one_pow]; exact Subtype.ext h.symm)
  have hPar := (parabolic_iff_not_axial_of_deck R.val _ b.property hn).mpr hax
  obtain ⟨i,d,m,_,he⟩ := (P.complete _).mp hPar
  have he' : b = (d * P.generator i * d⁻¹) ^ m := by rw [conj_zpow]; exact he
  refine ⟨boundary P i,Quot.sound ⟨d,?_⟩⟩
  rcases eq_or_inv_of_primitive_zpow _ _ hp m he' with h|h
  · exact Or.inl h
  exact Or.inr (by rw [h,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc])

theorem make (b : Deck R.val) (hp : ∀ d : Deck R.val, ∀ n : ℕ, 2 ≤ n → d ^ n ≠ b)
    (hb : IsAxial (E ρ b : PSL2)) : ∃ a : PSLAxis (A₀), a.deck = E ρ b := by
  obtain ⟨f,hf,T,hT,ht⟩ := hb
  refine ⟨⟨E ρ b,f,hf,T,hT,ht,?_⟩,rfl⟩
  intro d m hm he
  exact hp ((E ρ).symm d) m hm (by
    apply (E ρ).injective
    rw [map_pow,MulEquiv.apply_symm_apply,he])

theorem boundary_embedded (i : Fin n) (hi : 0 < L i) :
    ∃ a : PSLAxis (A₀), a.deck = E ρ (P.generator i) ∧ Embedded a := by
  obtain ⟨a,he⟩ := make ρ _ (P.primitive i).2 (ρ.property.boundary_axial i hi)
  let C := coreDomain (A₀).val.group
  have hC : range a.axis ⊆ frontier C := by
    rw [← axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates,he]
    exact ρ.property.boundary_frontier i hi
  refine ⟨a,he,?_⟩
  intro s hs t ht hst
  obtain ⟨d,hd⟩ := (projection_eq_iff (A₀) _ _).mp hst
  apply same_range_time a d _ hs ht hd
  by_contra hn
  let f := fun u => (d : PSL2) • a.axis u
  have hf : Isometry f := (isometry_smul ℍ (d : PSL2)).comp a.isometry
  have hr : range f = (fun x : ℍ => (d : PSL2) • x) '' range a.axis := by
    rw [← range_comp]
    rfl
  rw [← hr] at hn
  obtain ⟨z,hz,hzi,_⟩ := exists_crossing_point_in_neighborhood C (coreDomain_convex _)
    (coreDomain_closed _) ρ.property.core_interior_nonempty a.axis f a.isometry hf hC hn
    (mem_range_self t) ⟨s, hd⟩ univ isOpen_univ (mem_univ _)
  have hfr : z ∈ frontier C := by
    rw [hr] at hz
    have hh := Set.image_mono (f := fun x : ℍ => (d : PSL2) • x) hC hz
    have h := (Homeomorph.smul (d : PSL2)).image_frontier C
    change (fun x : ℍ => (d : PSL2) • x) '' frontier C =
      frontier ((fun x : ℍ => (d : PSL2) • x) '' C) at h
    rw [h,coreDomain_smul] at hh
    exact hh
  exact hfr.2 hzi

end WP.V5.GenuineChildCut.TightMarkedCaps
end
