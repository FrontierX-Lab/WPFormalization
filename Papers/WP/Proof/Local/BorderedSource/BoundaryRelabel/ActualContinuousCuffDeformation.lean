import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousAxialPhysicalTranslation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffPresentation
import Mathlib.Topology.ContinuousMap.Algebra

/-! Extend each original physical cut deformation to its entire
deck group with the actual joint evaluation topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier

private def continuousEvalHom {X : Type} [TopologicalSpace X] (x : X) :
    C(X, PSL2) →* PSL2 where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl

private def continuousRepresentationsHom {X : Type} [TopologicalSpace X]
    {R : CofiniteSurfaceGroup} (rho : X → Representation R) (hR : Continuous rho) :
    Deck R.val →* C(X, PSL2) where
  toFun d := ⟨fun x => (rho x).hom d,(continuous_representation_evaluation R d).comp hR⟩
  map_one' := ContinuousMap.ext fun x => (rho x).hom.map_one
  map_mul' d e := ContinuousMap.ext fun x => (rho x).hom.map_mul d e

private theorem continuousAxial_commutes_wall {R : CofiniteSurfaceGroup} {b : PSLAxis R.val}
    (D : CutSides b) (rho : Representation R) (h : IsAxial (rho.hom b.deck))
    (t : ℝ) (z : wallStabilizer b) :
    Commute (actualAxialPhysicalTranslation ⟨rho.hom b.deck,h⟩ t) (rho.hom z.val) := by
  have hz : z.val ∈ Subgroup.zpowers b.deck :=
    Eq.mp (congrArg (fun H : Subgroup (Deck R.val) => z.val ∈ H) D.edgeCyclic) z.property
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  have he : rho.hom z.val = (rho.hom b.deck)^k := by rw [←hk,map_zpow]
  rw [he]
  exact (actualAxialPhysicalTranslation_commute ⟨rho.hom b.deck,h⟩ t).zpow_right k

private def evaluateContinuousFamily {X : Type} [TopologicalSpace X]
    {R : CofiniteSurfaceGroup} (m : Deck R.val →* C(X, PSL2)) (x : X) : Representation R :=
  ⟨(continuousEvalHom x).comp m⟩

private theorem evaluateContinuousFamily_continuous {X : Type} [TopologicalSpace X]
    {R : CofiniteSurfaceGroup} (m : Deck R.val →* C(X, PSL2)) :
    Continuous (evaluateContinuousFamily m) :=
  continuous_induced_rng.mpr (continuous_pi fun d => (m d).continuous)

/-- The exact original separating or HNN cut deformation exists as a
jointly continuous family of raw representations, retaining the initial
reference group and the actual original side and stable-letter equations. -/
theorem original_continuous_cuff_deformation
    {X : Type} [TopologicalSpace X] {R : CofiniteSurfaceGroup}
    (b : PSLAxis R.val) (D : CutSides b)
    (hPr : SeparatingPresentation.{0} D ∨ ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S)
    (rho : X → Representation R) (hR : Continuous rho)
    (hAx : ∀ x, IsAxial ((rho x).hom b.deck)) (time : X → ℝ) (hTime : Continuous time) :
    ∃ sigma : X → Representation R, Continuous sigma ∧
      ∀ x, ∃ A : SL(2,ℝ),
        (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D (rho x) (sigma x) A (time x)) ∨
        ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧
          NonseparatingTwistRelation S (rho x) (sigma x) A (time x) := by
  let g (x : X) : AxialPSL := ⟨(rho x).hom b.deck,hAx x⟩
  have hg : Continuous g :=
    ((continuous_representation_evaluation R b.deck).comp hR).subtype_mk _
  let r := continuousRepresentationsHom rho hR
  have hIn : Continuous (fun x : X => (g x,time x)) := hg.prodMk hTime
  have hTr := continuous_actualAxialPhysicalTranslation.comp hIn
  let T : C(X,PSL2) := ⟨fun x => actualAxialPhysicalTranslation (g x) (time x),hTr⟩
  have hEdge (z : wallStabilizer b) : Commute T (r z.val) := by
    show T * r z.val = r z.val * T
    apply ContinuousMap.ext
    intro x
    exact continuousAxial_commutes_wall D (rho x) (hAx x) (time x) z
  let f := r.comp (componentStabilizer b D.left).subtype
  rcases hPr with hSep | ⟨S,hHNN⟩
  · let h := (MulAut.conj T).toMonoidHom.comp (r.comp (componentStabilizer b D.right).subtype)
    have hAgree (z : wallStabilizer b) : f (edgeToLeft D z) = h (edgeToRight D z) := by
      change r z.val = T * r z.val * T⁻¹
      rw [(hEdge z).eq]; group
    obtain ⟨m,hm,_⟩ := hSep.2 (C(X,PSL2)) f h hAgree
    refine ⟨evaluateContinuousFamily m,evaluateContinuousFamily_continuous m,?_⟩
    intro x
    obtain ⟨A,hL,hA,hT⟩ := exists_actualAxialPhysicalTranslation_frame (g x)
    refine ⟨A,Or.inl ⟨hSep,⟨hL,hA⟩,?_⟩⟩
    refine ⟨fun d => ?_,fun d => ?_⟩
    · exact congrArg (fun a : C(X,PSL2) => a x) (hm.1 d)
    · have he := congrArg (fun a : C(X,PSL2) => a x) (hm.2 d)
      change (m d.val) x = T x * (r d.val) x * (T x)⁻¹ at he
      change (m d.val) x = _
      rw [show T x = physicalAxisTranslation A (time x) from hT (time x)] at he
      exact he
  · let k := T * r S.stableLetter
    have hAgree (z : wallStabilizer b) :
        k⁻¹ * f (edgeToLeft D z) * k = f (edgeConjugateLeft S z) := by
      change (T * r S.stableLetter)⁻¹ * r z.val * (T * r S.stableLetter) =
        r (S.stableLetter⁻¹ * z.val * S.stableLetter)
      simp only [mul_inv_rev,map_mul,map_inv]
      calc
        _ = (r S.stableLetter)⁻¹ * T⁻¹ * (r z.val * T) * r S.stableLetter := by group
        _ = _ := by rw [←(hEdge z).eq]; group
    obtain ⟨m,hm,_⟩ := hHNN (C(X,PSL2)) f k hAgree
    refine ⟨evaluateContinuousFamily m,evaluateContinuousFamily_continuous m,?_⟩
    intro x
    obtain ⟨A,hL,hA,hT⟩ := exists_actualAxialPhysicalTranslation_frame (g x)
    refine ⟨A,Or.inr ⟨S,hHNN,⟨hL,hA⟩,?_,?_⟩⟩
    · intro d
      exact congrArg (fun a : C(X,PSL2) => a x) (hm.2 d)
    · have he := congrArg (fun a : C(X,PSL2) => a x) hm.1
      change (m S.stableLetter) x = T x * (r S.stableLetter) x at he
      change (m S.stableLetter) x = _
      rw [show T x = physicalAxisTranslation A (time x) from hT (time x)] at he
      exact he

#print axioms original_continuous_cuff_deformation

end WP.V5.BoundaryRelabelProposal
