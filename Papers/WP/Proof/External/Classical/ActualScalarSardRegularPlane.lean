import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! The nonflat critical points of a planar scalar function sit locally on
regular level curves of a first derivative. -/

noncomputable section
open Set Function Filter MeasureTheory Topology
open scoped ContDiff
set_option autoImplicit false

namespace WP.External.Classical

private theorem exists_complementary_plane_coordinate
    (A : (ℝ × ℝ) →L[ℝ] ℝ) (hA : A ≠ 0) :
    ∃ k : (ℝ × ℝ) →L[ℝ] ℝ, ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = k.prod A := by
  have hBasis (x : ℝ × ℝ) : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hEither : A (1,0) ≠ 0 ∨ A (0,1) ≠ 0 := by
    by_contra! hn
    apply hA
    apply ContinuousLinearMap.ext
    intro x
    rw [hBasis x,map_add,map_smul,map_smul,hn.1,hn.2]
    simp
  have hExtend (k : (ℝ × ℝ) →L[ℝ] ℝ) (hK : ∀ x, (k.prod A) x = 0 → x = 0) :
      ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = k.prod A := by
    let L := k.prod A
    have hL : Injective L := by
      intro x y h
      apply sub_eq_zero.mp
      apply hK
      change L (x - y) = 0
      rw [map_sub,h,sub_self]
    have hKer : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hL
    have hRange : L.range = ⊤ := LinearMap.ker_eq_bot_iff_range_eq_top.mp hKer
    exact ⟨ContinuousLinearEquiv.ofBijective L hKer hRange,rfl⟩
  obtain h1 | h2 := hEither
  · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,hExtend _ ?_⟩
    intro x hx
    have hx2 : x.2 = 0 := congrArg Prod.fst hx
    have hxA : A x = 0 := congrArg Prod.snd hx
    have hx1 : x.1 = 0 := by
      rw [hBasis x, map_add, map_smul, map_smul, hx2, zero_smul, add_zero, smul_eq_mul] at hxA
      exact (mul_eq_zero.mp hxA).resolve_right h1
    exact Prod.ext hx1 hx2
  · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,hExtend _ ?_⟩
    intro x hx
    have hx1 : x.1 = 0 := congrArg Prod.fst hx
    have hxA : A x = 0 := congrArg Prod.snd hx
    have hx2 : x.2 = 0 := by
      rw [hBasis x, map_add, map_smul, map_smul, hx1, zero_smul, zero_add, smul_eq_mul] at hxA
      exact (mul_eq_zero.mp hxA).resolve_right h2
    exact Prod.ext hx1 hx2

private theorem critical_values_null_on_regular_derivative_chart
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (g : (ℝ × ℝ) → ℝ) (hg : ContDiffOn ℝ 2 g U)
    (a : ℝ × ℝ) (ha : a ∈ U) (hga : fderiv ℝ g a = 0)
    (hAa : fderiv ℝ (fderiv ℝ g) a ≠ 0) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ a ∈ V ∧
      volume (g '' {x ∈ V | fderiv ℝ g x = 0}) = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ (fderiv ℝ g) a v ≠ 0 := by
    by_contra! h
    exact hAa (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ : ∃ u, fderiv ℝ (fderiv ℝ g) a v u ≠ 0 := by
    by_contra! h
    exact hv (ContinuousLinearMap.ext h)
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  let q : (ℝ × ℝ) → ℝ := ev ∘ fderiv ℝ g
  let A := ev.comp (fderiv ℝ (fderiv ℝ g) a)
  have hA : A ≠ 0 := fun he => hu (congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f v) he)
  obtain ⟨k,D,hD⟩ := exists_complementary_plane_coordinate A hA
  let F (p : ℝ × ℝ) := (k p,q p)
  have hG : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  have hGa : ContDiffAt ℝ 1 (fderiv ℝ g) a := (hG a ha).contDiffAt (hU.mem_nhds ha)
  have hQa : ContDiffAt ℝ 1 q a := ev.contDiff.contDiffAt.comp a hGa
  have hFa : ContDiffAt ℝ 1 F a := k.contDiff.contDiffAt.prodMk hQa
  have hQa' : HasFDerivAt q A a := ev.hasFDerivAt.comp a (hGa.differentiableAt (by simp)).hasFDerivAt
  have hFa' : HasFDerivAt F (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) a := by
    rw [hD]
    exact k.hasFDerivAt.prodMk hQa'
  let P := hFa.toOpenPartialHomeomorph F hFa' (by simp)
  have haP : a ∈ P.source := hFa.mem_toOpenPartialHomeomorph_source hFa' (by simp)
  have hInv : ContDiffAt ℝ 1 P.symm (F a) := hFa.to_localInverse hFa' (by simp)
  have hTarget : F a ∈ P.target := P.map_source haP
  let T := P.target ∩ {z : ℝ × ℝ | ContDiffAt ℝ 1 P.symm z}
  have hT : IsOpen T := by
    refine P.open_target.inter (isOpen_iff_mem_nhds.mpr ?_)
    intro z hz
    have h : ContDiffAt ℝ 1 P.symm z := hz
    exact h.eventually (by simp)
  have hFaT : F a ∈ T := ⟨hTarget,hInv⟩
  let V := U ∩ (P.source ∩ P ⁻¹' T)
  have hV : IsOpen V := hU.inter (P.isOpen_inter_preimage hT)
  have haV : a ∈ V := ⟨ha,haP,hFaT⟩
  refine ⟨V,hV,haV,?_⟩
  let L (t : ℝ) := (t,q a)
  let S := {t : ℝ | L t ∈ T ∧ P.symm (L t) ∈ V ∧ fderiv ℝ g (P.symm (L t)) = 0}
  let f (t : ℝ) := g (P.symm (L t))
  have hL (t : ℝ) : DifferentiableAt ℝ L t :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hf (t : ℝ) (ht : t ∈ S) : HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) S t := by
    have hDiff : ContDiffAt ℝ 1 P.symm (L t) := ht.1.2
    have hp := hDiff.differentiableAt (by simp)
    have hgp := (hg.differentiableOn (by simp) _ ht.2.1.1).differentiableAt
      (hU.mem_nhds ht.2.1.1)
    have h := hgp.hasFDerivAt.comp t (hp.hasFDerivAt.comp t (hL t).hasFDerivAt)
    change HasFDerivAt f _ t at h
    rw [ht.2.2, ContinuousLinearMap.zero_comp] at h
    exact h.hasFDerivWithinAt
  have hNull : volume (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hf (by simp)
  apply measure_mono_null _ hNull
  rintro _ ⟨p,hp,rfl⟩
  have heq : L (P p).1 = P p := by
    apply Prod.ext
    · rfl
    · change q a = q p
      have hp0 : fderiv ℝ g p = 0 := hp.2
      simp only [q,comp_apply,hga,hp0,ContinuousLinearMap.map_zero]
  have hBack : P.symm (L (P p).1) = p := by
    rw [heq,P.left_inv hp.1.2.1]
  refine ⟨(P p).1,⟨?_,?_,?_⟩,congrArg g hBack⟩
  · rw [heq]
    exact hp.1.2.2
  · rw [hBack]
    exact hp.1
  · rw [hBack]
    exact hp.2

/-- A twice continuously differentiable scalar function on the plane
maps its critical points with nonzero Hessian to a Lebesgue null set. -/
theorem scalar_plane_regular_derivative_critical_values_null
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (g : (ℝ × ℝ) → ℝ) (hg : ContDiffOn ℝ 2 g U) :
    volume (g '' {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x ≠ 0}) = 0 := by
  classical
  let S := {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x ≠ 0}
  by_cases hSE : S.Nonempty
  · let : Nonempty S := hSE.to_subtype
    have hLocal (a : S) := critical_values_null_on_regular_derivative_chart U hU g hg a.val
      a.property.1 a.property.2.1 a.property.2.2
    choose V hV ha hNull using hLocal
    obtain ⟨b,hb⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover V hV
      (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,ha ⟨p,hp⟩⟩)
    let X (n : ℕ) := {x ∈ V (b n) | fderiv ℝ g x = 0}
    have hSX : S ⊆ ⋃ n, X n := by
      intro p hp
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hb hp)
      exact mem_iUnion.mpr ⟨n,hn,hp.2.1⟩
    apply measure_mono_null (image_mono hSX)
    rw [image_iUnion, measure_iUnion_null_iff]
    exact fun n => hNull (b n)
  · change volume (g '' S) = 0
    simp [Set.not_nonempty_iff_eq_empty.mp hSE]

end WP.External.Classical
