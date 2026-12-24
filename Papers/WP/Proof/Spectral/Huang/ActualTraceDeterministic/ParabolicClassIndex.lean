import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.TruncatedCuspSupport
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex

/-! The original nonidentity parabolic conjugacy classes have one actual
cusp label and one nonzero signed translation exponent. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Stage1.CyclicUnfold
open Set
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem labelled_primitive_parabolic (i : Fin C.atlas.count) :
    C.atlas.generator i ∈ primitiveParabolics C.lift.group :=
  ⟨(generator_primitive C i).1,generator_abs_trace C i,(generator_primitive C i).2⟩

private theorem cusp_conjugation_power_label (i j : Fin C.atlas.count) (k m : ℤ) (hm : m ≠ 0)
    (a : C.lift.group)
    (he : a * (C.atlas.generator i) ^ k * a⁻¹ = (C.atlas.generator j) ^ m) :
    i = j ∧ Commute a (C.atlas.generator j) := by
  let u := C.atlas.generator i
  let v := C.atlas.generator j
  let w := a*u*a⁻¹
  have hComm : Commute w (v^m) := by
    have h := ((Commute.refl u).zpow_right k).map (MulAut.conj a).toMonoidHom
    change Commute w ((MulAut.conj a) (u^k)) at h
    rw [MulAut.conj_apply,he] at h
    exact h
  have hCent := actual_unit_cusp_centralizer_power C.lift.group (C.atlas.scaling j) v
    (labelled_primitive_parabolic C j) (generator_signed_frame C j) m hm
  have hw : w ∈ Subgroup.zpowers v := by
    rw [← hCent, Subgroup.mem_centralizer_singleton_iff]
    exact hComm.eq
  obtain ⟨s,hs⟩ := hw
  have hw₀ : w ≠ 1 := by
    have h := (generator_primitive C i).1
    change (MulAut.conj a) u ≠ 1
    rw [← map_one (MulAut.conj a)]
    exact (MulAut.conj a).injective.ne h
  have hwP : ∀ η : C.lift.group, ∀ r : ℕ, 2 ≤ r → η^r ≠ w :=
    primitive_conjugate a u (generator_primitive C i).2
  have hx := primitive_zpow_exponent v w hw₀ hwP s hs.symm
  have hLabel : i = j := by
    by_contra hij
    apply C.peripheral.distinct (C.labels.symm i) (C.labels.symm j)
      (fun hh => hij (C.labels.symm.injective hh))
    refine ⟨C.lift.equivalence a, ?_⟩
    rcases hx with h | h
    · left
      have hv : v = a*u*a⁻¹ := by simpa only [h,zpow_one,w] using hs
      simpa only [map_mul,map_inv,generator_peripheral,u,v] using congrArg C.lift.equivalence hv
    · right
      have hv : v = a*u⁻¹*a⁻¹ := by
        have hh : w = v⁻¹ := by simpa only [h,zpow_neg_one] using hs.symm
        calc
          v = w⁻¹ := by rw [hh,inv_inv]
          _ = _ := by unfold w; group
      simpa only [map_mul,map_inv,generator_peripheral,u,v] using congrArg C.lift.equivalence hv
  refine ⟨hLabel,?_⟩
  subst i
  have hW : Commute v w := by
    rw [← hs]
    exact (Commute.refl v).zpow_right s
  exact commute_of_commute_conjugate_parabolic C.lift.group a v
    (generator_primitive C j).1 (generator_abs_trace C j) hW

/-- Conjugate nonzero powers of original normalized cusp generators have
exactly the same cusp and signed exponent. -/
theorem source_cusp_conjugacy_key_unique (i j : Fin C.atlas.count) (k m : ℤ) (hm : m ≠ 0)
    (a : C.lift.group)
    (he : a * (C.atlas.generator i) ^ k * a⁻¹ = (C.atlas.generator j) ^ m) :
    i = j ∧ k = m := by
  obtain ⟨rfl,hC⟩ := cusp_conjugation_power_label C i j k m hm a he
  let γ := C.atlas.generator i
  let P := C.atlas.scaling i
  have hpow : (γ^k : C.lift.group) = γ^m := by
    change a*γ^k*a⁻¹ = γ^m at he
    rw [(hC.zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one] at he
    exact he
  have hAt := congrArg (fun z : C.lift.group => (z:SL(2,ℝ)) • (P • UpperHalfPlane.I)) hpow
  simp only [Subgroup.coe_zpow] at hAt
  rw [framed_parabolic_zpow P γ 1 (generator_signed_frame C i),
    framed_parabolic_zpow P γ 1 (generator_signed_frame C i), mul_one,mul_one] at hAt
  have hRe := congrArg UpperHalfPlane.re ((isometry_smul ℍ P).injective hAt)
  simp only [UpperHalfPlane.vadd_re] at hRe
  refine ⟨rfl,?_⟩
  exact_mod_cast (add_right_cancel hRe)

/-- The labelled cusp powers represent exactly the actual parabolic elements
of the coherent deck group. -/
theorem source_parabolic_labelled_iff (a : C.lift.group) :
    IsParabolicPSL (C.lift.equivalence a : PSL2) ↔
      ∃ (i : Fin C.atlas.count) (g : C.lift.group) (k : ℤ), k ≠ 0 ∧
        a = g*(C.atlas.generator i)^k*g⁻¹ := by
  let e := C.lift.equivalence
  constructor
  · intro hpar
    obtain ⟨j,g,k,hk,he⟩ := (C.peripheral.complete (e a)).mp hpar
    refine ⟨C.labels j,e.symm g,k,hk,e.injective ?_⟩
    simpa only [map_mul,map_inv,map_zpow,generator_peripheral,e,
      MulEquiv.apply_symm_apply,Equiv.symm_apply_apply] using he
  · rintro ⟨i,g,k,hk,he⟩
    apply (C.peripheral.complete (e a)).mpr
    refine ⟨C.labels.symm i,e g,k,hk,?_⟩
    simpa only [map_mul,map_inv,map_zpow,generator_peripheral,e] using congrArg e he

/-- The same labelled PSL cusp structure enumerates the true parabolic SL
deck conjugacy classes, with no independent catalogue. -/
theorem source_parabolic_conjugacy_key (a : C.lift.group)
    (ha : a ≠ 1) (hp : |Matrix.trace (a : SL(2, ℝ)).val| = 2) :
    ∃! p : Fin C.atlas.count × {k : ℤ // k ≠ 0},
      ∃ g : C.lift.group, a = g*(C.atlas.generator p.1)^(p.2:ℤ)*g⁻¹ := by
  let e := C.lift.equivalence
  have hnt : (e a : PSL2) ≠ 1 := by
    intro h
    apply ha (e.injective ?_)
    rw [map_one]
    exact Subtype.ext h
  have hpar : IsParabolicPSL (e a : PSL2) :=
    primitive_trace_two_parabolic hnt (a:SL(2,ℝ)) (C.lift.projects a) hp
  obtain ⟨i,b,k,hk,hActual⟩ := (source_parabolic_labelled_iff C a).mp hpar
  refine ⟨(i,⟨k,hk⟩),⟨b,hActual⟩,?_⟩
  rintro ⟨j,m⟩ ⟨c,hc⟩
  have h : (b⁻¹*c)*(C.atlas.generator j)^(m:ℤ)*(b⁻¹*c)⁻¹ = (C.atlas.generator i)^k := calc
    _ = b⁻¹*(c*(C.atlas.generator j)^(m:ℤ)*c⁻¹)*b := by group
    _ = b⁻¹*a*b := by rw [hc]
    _ = _ := by rw [hActual]; group
  obtain ⟨hi,hm⟩ := source_cusp_conjugacy_key_unique C j i (m:ℤ) k hk (b⁻¹*c) h
  exact Prod.ext hi (Subtype.ext hm)

end WP.V5.AmbientSpectral
