import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames

/-! Multiplication by one original closed ideal frame on the second ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange

namespace WP.Geometry.SectionConormal

variable {X A B C : Scheme.{0}} (σ : A ⟶ X) (τ : B ⟶ X) (δ : C ⟶ X)
  [IsClosedImmersion σ] [IsClosedImmersion τ] [IsClosedImmersion δ]
  (hProduct : δ.ker = σ.ker * τ.ker)

/-- The section read as one in a genuine closed ideal frame. -/
abbrev actualClosedIdealFrameGenerator (U : X.Opens) (e : (ideal σ).over U ≅ (unit X).over U) :=
  e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))

set_option maxRecDepth 2700 in
set_option maxHeartbeats 3350000 in
include hProduct in
/-- On an affine subopen of an actual Cartier frame, multiplication by its
original generator bijects the second ideal with the original product ideal. -/
theorem actualClosedIdealFrameMultiplication_bijective_of_sections {U : X.Opens}
    (e : (ideal σ).over U ≅ (unit X).over U) (V : X.affineOpens) (hV : V.val ≤ U)
    (multiply : Γ(ideal σ, V.val) → Γ(ideal τ, V.val) → Γ(ideal δ, V.val))
    (hMultiply : ∀ a b, (show Γ(X, V.val) from (inclusion δ).app V.val (multiply a b)) =
      (show Γ(X, V.val) from (inclusion σ).app V.val a) * (show Γ(X, V.val) from (inclusion τ).app V.val b)) :
    Function.Bijective (fun b : Γ(ideal τ, V.val) ↦
      multiply ((ideal σ).presheaf.map (homOfLE hV).op (actualClosedIdealFrameGenerator σ U e)) b) := by
  let a := actualClosedIdealFrameGenerator σ U e
  let W := op (Over.mk (homOfLE hV))
  let E := e.inv.val.app W
  let R := Γ(X, V.val)
  let r : R := (inclusion σ).app V.val (E (1 : R))
  have ha : (ideal σ).presheaf.map (homOfLE hV).op a = E (1 : R) := by
    let k : Over.mk (homOfLE hV) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV)
    have h := PresheafOfModules.naturality_apply e.inv.val k.op (1 : Γ(X, U))
    change E (X.presheaf.map (homOfLE hV).op (1 : Γ(X, U))) =
      (ideal σ).presheaf.map (homOfLE hV).op a at h
    rw [map_one] at h
    exact h.symm
  let F : R →ₗ[R] R := ((inclusion σ).val.app (op V.val)).hom.comp E.hom
  have hOne : F (1 : R) = r := rfl
  have hF (x : R) : F x = x * r := by
    calc
      F x = F (x • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = x • F (1 : R) := F.map_smul x 1
      _ = x * r := by rw [hOne, smul_eq_mul]
  have hE : Function.Bijective E := by
    change Function.Bijective ((SheafOfModules.evaluation (R := X.ringCatSheaf.over U) W).map e.inv)
    exact ConcreteCategory.bijective_of_isIso _
  have hI : Function.Injective F := (inclusion_injective σ V.val).comp hE.injective
  have hr : IsLeftRegular r := by
    intro x y hxy
    apply hI
    simpa only [hF, mul_comm r] using hxy
  have hSpan : σ.ker.ideal V = Ideal.span {r} := by
    ext x
    change x ∈ {z : R | z ∈ σ.ker.ideal V} ↔ x ∈ Ideal.span {r}
    rw [← inclusion_range σ V, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := hE.surjective z
      exact ⟨y, by rw [← hy]; exact (hF y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨E y, (hF y).trans hy⟩
  have hMul (b : Γ(ideal τ, V.val)) :
      (show R from (inclusion δ).app V.val
        (multiply ((ideal σ).presheaf.map (homOfLE hV).op a) b)) =
        r * (show R from (inclusion τ).app V.val b) := by
    rw [hMultiply, ha]
  constructor
  · intro b c h
    apply inclusion_injective τ V.val
    apply hr
    exact (hMul b).symm.trans ((congrArg ((inclusion δ).app V.val) h).trans (hMul c))
  · intro c
    have hc : (show R from (inclusion δ).app V.val c) ∈ δ.ker.ideal V := by
      change (show R from (inclusion δ).app V.val c) ∈ {z : R | z ∈ δ.ker.ideal V}
      rw [← inclusion_range δ V]
      exact ⟨c, rfl⟩
    have hProductAtV : δ.ker.ideal V = σ.ker.ideal V * τ.ker.ideal V :=
      (congrArg (fun J : X.IdealSheafData => J.ideal V) hProduct).trans rfl
    have hSpanProduct : δ.ker.ideal V = Ideal.span {r} * τ.ker.ideal V :=
      hProductAtV.trans (congrArg (fun J : Ideal R => J * τ.ker.ideal V) hSpan)
    obtain ⟨b₀, hb₀, hb⟩ := Ideal.mem_span_singleton_mul.mp (hSpanProduct ▸ hc)
    obtain ⟨b, hbb⟩ : b₀ ∈ Set.range ((inclusion τ).app V.val) := by
      rw [inclusion_range τ V]
      exact hb₀
    refine ⟨b, (inclusion_injective δ V.val) ?_⟩
    exact (hMul b).trans ((congrArg (r * ·) hbb).trans hb)

end WP.Geometry.SectionConormal
