import Papers.WP.Proof.Local.MarkedReference.ActualEndDeckTransport
import Papers.WP.Proof.Topology.ClosedCylinderEndNeighborhoods
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! The normalizer of a lifted marked cusp comparison is obtained by
lifting its actual entire half-cylinder chart from the original cyclic cover. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Topology
open WP.Geometry.HyperbolicMargulis (inFrame)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable (Ω : Subgroup SL(2, ℝ)) [DiscreteTopology Ω] [IsCancelSMul Ω ℍ]
  (a : ℝ) (ha : 0 < a) (ha' : a < 1/4) (c : ParabolicCuspClass Ω)

local notation "S" => actualClosedCuspCylinders Ω a ha ha'
local notation "P" => cuspClassFrame Ω c
local notation "s" => cuspClassShift Ω c
local notation "α" => (cuspClassPrimitive Ω c).val
local notation "A" => cuspCutHeight s a
local notation "D" => Subgroup.zpowers (α : SL(2, ℝ))
local notation "E" => parabolicQuotientHomeomorph P α s (cuspClassFrame_form Ω c)

/-- The actual cylinder chart identifies the literal cyclic quotient point,
with height equal to its radius plus its genuine cutoff. -/
def actualCuspCyclicChart : C((S).ends c,OrbitSurface D) :=
  ⟨fun p => (E).symm (((S).chart c p).2,A+((S).chart c p).1.val),
    (E).symm.continuous.comp (((S).chart c).continuous.snd.prodMk
      (continuous_const.add (continuous_subtype_val.comp ((S).chart c).continuous.fst)))⟩

theorem actualCuspCyclicChart_inclusion (p : (S).ends c) :
    cuspInclusion Ω α (actualCuspCyclicChart Ω a ha ha' c p) = p.val := by
  let T := actualClosedTailHomeomorph Ω α (cuspClassPrimitive Ω c).property P s
    (cuspClassFrame_form Ω c) (cuspClassShift_ne_zero Ω c) a ha ha'
  let B := Homeomorph.setCongr (congrArg closure (cuspClassRegionAt_representative Ω a c))
  let w := T.symm (B p)
  have hR : A+((S).chart c p).1.val = w.2.val := by
    change A+(w.2.val-A) = w.2.val
    ring
  change actualCylinderInclusion Ω α P s (cuspClassFrame_form Ω c) (w.1,A+((S).chart c p).1.val) = p.val
  rw [hR,← actualClosedTailHomeomorph_coe]
  exact congrArg Subtype.val (T.apply_symm_apply (B p))

/-- In the original genuine cusp, any prescribed horizontal representative
at a chart's exact height projects to the same actual point. -/
theorem actualCuspCyclicChart_real_projection (p : (S).ends c) (x : ℝ)
    (hx : (x : AddCircle s) = ((S).chart c p).2) :
    OrbitSurface.projection Ω ((cuspCoordinates P).symm (x,A+((S).chart c p).1.val)) = p.val := by
  let z := (cuspCoordinates P).symm (x,A+((S).chart c p).1.val)
  have hC := (cuspCoordinates P).apply_symm_apply (x,A+((S).chart c p).1.val)
  have hZ : E (OrbitSurface.projection D z) = E (actualCuspCyclicChart Ω a ha ha' c p) := by
    rw [parabolicQuotientHomeomorph_projection]
    change (((cuspCoordinates P z).1 : AddCircle s),(cuspCoordinates P z).2) =
      E ((E).symm (((S).chart c p).2,A+((S).chart c p).1.val))
    rw [(E).apply_symm_apply,show cuspCoordinates P z = _ from hC,hx]
  rw [← cuspInclusion_projection Ω α, (E).injective hZ,actualCuspCyclicChart_inclusion]

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (b : ℝ) (hb : 0 < b) (hb' : b < 1/4) (d : ParabolicCuspClass Λ)

local notation "T" => actualClosedCuspCylinders Λ b hb hb'
local notation "Q" => cuspClassFrame Λ d
local notation "t" => cuspClassShift Λ d
local notation "β" => (cuspClassPrimitive Λ d).val
local notation "B" => cuspCutHeight t b
local notation "K" => Subgroup.zpowers (β : SL(2, ℝ))
local notation "E'" => parabolicQuotientHomeomorph Q β t (cuspClassFrame_form Λ d)

/-- The exact radial comparison in the original quotients lifts to one
fixed actual translated horoball, with absolute heights read continuously
throughout its entire normalized closed upper half-cylinder. -/
theorem actual_cusp_radial_lift
    (H : OrbitSurface Ω ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ)
    (hG : ∀ x, OrbitSurface.projection Λ (G x) = H (OrbitSurface.projection Ω x))
    (R : ℝ) (hR₀ : 0 ≤ R)
    (hR : ∀ p : (S).ends c, R ≤ ((S).chart c p).1.val →
      ∃ q : (T).ends d, q.val = H p.val ∧ ((T).chart d q).1 = ((S).chart c p).1) :
    ∃ δ : Λ,
      (∀ (x : ℝ) (y : ℝ), R ≤ y →
        (cuspCoordinates Q ((δ : SL(2, ℝ))⁻¹ • G ((cuspCoordinates P).symm (x,A+y)))).2 = B+y) ∧
      OrbitSurface.projection K ((δ : SL(2, ℝ))⁻¹ • G ((cuspCoordinates P).symm (0,A+R))) =
        OrbitSurface.projection K ((δ : SL(2, ℝ))⁻¹ • G ((cuspCoordinates P).symm (s,A+R))) := by
  let X := ℝ × Ici R
  let : ContractibleSpace (Ici R) := (convex_Ici R).contractibleSpace ⟨R,le_refl R⟩
  let : LocallyPathConnectedSpace (Ici R) := (convex_Ici R).locallyPathConnectedSpace
  let r (p : X) : Ici (0 : ℝ) := ⟨p.2.val,hR₀.trans p.2.property⟩
  let h (p : X) : (S).ends c := ((S).chart c).symm (r p,(p.1 : AddCircle s))
  let f : C(X,ℍ) := ⟨fun p => (cuspCoordinates P).symm (p.1,A+p.2.val),
    ((cuspCoordinates P).symm.continuous.comp
      (continuous_fst.prodMk (continuous_const.add (continuous_subtype_val.comp continuous_snd))))⟩
  have hh (p : X) : (S).chart c (h p) = (r p,(p.1 : AddCircle s)) := ((S).chart c).apply_symm_apply _
  have hSrc (p : X) : OrbitSurface.projection Ω (f p) = (h p).val := by
    have he := actualCuspCyclicChart_real_projection Ω a ha ha' c (h p) p.1 (by rw [hh])
    rwa [hh] at he
  have hEnd (p : X) : ∃ q : (T).ends d, q.val = H (OrbitSurface.projection Ω (f p)) ∧
      ((T).chart d q).1.val = p.2.val := by
    obtain ⟨q,hq,hr⟩ := hR (h p) (by rw [hh]; exact p.2.property)
    rw [hh] at hr
    exact ⟨q,hq.trans (congrArg H (hSrc p).symm),congrArg Subtype.val hr⟩
  have hMem (p : X) : H (OrbitSurface.projection Ω (f p)) ∈ (T).ends d := by
    obtain ⟨q,hq,_⟩ := hEnd p
    exact hq ▸ q.property
  let j : C(X,(T).ends d) := ⟨fun p => ⟨H (OrbitSurface.projection Ω (f p)),hMem p⟩,
    (H.continuous.comp ((OrbitSurface.continuous_projection Ω).comp f.continuous)).subtype_mk hMem⟩
  have hj (p : X) : ((T).chart d (j p)).1.val = p.2.val := by
    obtain ⟨q,hq,hr⟩ := hEnd p
    exact (Subtype.ext hq : q = j p) ▸ hr
  let v : C(X,OrbitSurface K) := (actualCuspCyclicChart Λ b hb hb' d).comp j
  let p₀ : X := (0,⟨R,le_refl R⟩)
  have hK : K ≤ Λ := Subgroup.zpowers_le.mpr (β).property
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Λ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Λ hK
  obtain ⟨z₀,hz₀⟩ := OrbitSurface.projection_surjective K (v p₀)
  obtain ⟨U,⟨hU₀,hUvs⟩,_⟩ := (OrbitSurface.projection_isCoveringMap K).existsUnique_continuousMap_lifts
    v p₀ z₀ hz₀
  have hU (p : X) : OrbitSurface.projection Λ (U p) = H (OrbitSurface.projection Ω (f p)) := by
    rw [← cuspInclusion_projection Λ β,show OrbitSurface.projection K (U p) = v p from congrFun hUvs p]
    exact actualCuspCyclicChart_inclusion Λ b hb hb' d (j p)
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Λ (U p₀) (G (f p₀))).mp
    ((hU p₀).trans (hG _).symm)
  let V : X → ℍ := fun p => (δ : SL(2, ℝ)) • U p
  have hV : OrbitSurface.projection Λ ∘ V = OrbitSurface.projection Λ ∘ (G ∘ f) := by
    funext p
    change OrbitSurface.projection Λ (δ • U p) = OrbitSurface.projection Λ (G (f p))
    rw [OrbitSurface.projection_smul Λ δ,hU,hG]
  have hEq := (OrbitSurface.projection_isCoveringMap Λ).eq_of_comp_eq
    ((continuous_const_smul (δ : SL(2, ℝ))).comp U.continuous) (G.continuous.comp f.continuous)
    hV p₀ hδ
  have hLocal (p : X) : (δ : SL(2, ℝ))⁻¹ • G (f p) = U p := by
    rw [← show V p = G (f p) from congrFun hEq p]
    exact inv_smul_smul _ _
  refine ⟨δ,fun x y hy => ?_,?_⟩
  · let p : X := (x,⟨y,hy⟩)
    have hUp : OrbitSurface.projection K (U p) = v p := congrFun hUvs p
    have hHeight := congrArg (fun q => (E' q).2) hUp
    rw [parabolicQuotientHomeomorph_projection] at hHeight
    change (cuspCoordinates Q (U p)).2 =
      (E' ((E').symm (((T).chart d (j p)).2,B+((T).chart d (j p)).1.val))).2 at hHeight
    rw [(E').apply_symm_apply,hj] at hHeight
    change (cuspCoordinates Q ((δ : SL(2, ℝ))⁻¹ • G (f p))).2 = B+y
    rw [hLocal p]
    exact hHeight
  · let p₁ : X := (s,⟨R,le_refl R⟩)
    have hfShift : f p₁ = α • f p₀ := by
      apply (cuspCoordinates P).injective
      change cuspCoordinates P (f p₁) = cuspCoordinates P ((α : SL(2, ℝ)) • f p₀)
      rw [cuspCoordinates_smul P α s (cuspClassFrame_form Ω c)]
      have h₀ : cuspCoordinates P (f p₀) = (0,A+R) := (cuspCoordinates P).apply_symm_apply _
      have h₁ : cuspCoordinates P (f p₁) = (s,A+R) := (cuspCoordinates P).apply_symm_apply _
      rw [h₀,h₁,zero_add]
    have hJ : j p₀ = j p₁ := by
      apply Subtype.ext
      change H (OrbitSurface.projection Ω (f p₀)) = H (OrbitSurface.projection Ω (f p₁))
      rw [hfShift,OrbitSurface.projection_smul Ω α]
    change OrbitSurface.projection K ((δ : SL(2, ℝ))⁻¹ • G (f p₀)) =
      OrbitSurface.projection K ((δ : SL(2, ℝ))⁻¹ • G (f p₁))
    rw [hLocal p₀,hLocal p₁,show OrbitSurface.projection K (U p₀) = v p₀ from congrFun hUvs p₀,
      show OrbitSurface.projection K (U p₁) = v p₁ from congrFun hUvs p₁]
    exact congrArg (actualCuspCyclicChart Λ b hb hb' d) hJ

end WP.V5.Local.MarkedReference
