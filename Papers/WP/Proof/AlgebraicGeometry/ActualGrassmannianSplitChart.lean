import Mathlib.RingTheory.Grassmannian
import Mathlib.LinearAlgebra.Prod

/-! The split charts of the quotient Grassmannian use matrices over the actual test ring. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- A submodule is in the split chart when the first summand maps isomorphically to the quotient. -/
def actualGrassmannianSplitCondition (N : Submodule R (V × W)) : Prop :=
  Function.Bijective (N.mkQ.comp (LinearMap.inl R V W))

private def chartProjection (L : W →ₗ[R] V) : V × W →ₗ[R] V :=
  LinearMap.fst R V W + L.comp (LinearMap.snd R V W)

@[simp] private theorem chartProjection_apply (L : W →ₗ[R] V) (v : V) (w : W) :
    chartProjection L (v, w) = v + L w :=
  rfl

private theorem chartProjection_surjective (L : W →ₗ[R] V) :
    Function.Surjective (chartProjection L) :=
  fun v => ⟨(v, 0), by simp⟩

private def chartQuotient (L : W →ₗ[R] V) :
    ((V × W) ⧸ (chartProjection L).ker) ≃ₗ[R] V :=
  (chartProjection L).quotKerEquivOfSurjective (chartProjection_surjective L)

private theorem chartQuotient_apply (L : W →ₗ[R] V) (z : V × W) :
    chartQuotient L ((chartProjection L).ker.mkQ z) = chartProjection L z :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

private theorem chartCondition (L : W →ₗ[R] V) :
    actualGrassmannianSplitCondition (chartProjection L).ker := by
  let q := (chartProjection L).ker.mkQ.comp (LinearMap.inl R V W)
  have h (v : V) : chartQuotient L (q v) = v := by
    rw [LinearMap.comp_apply, chartQuotient_apply]
    change chartProjection L (v, 0) = v
    simp
  have heq : q = (chartQuotient L).symm.toLinearMap := by
    ext v
    exact (chartQuotient L).injective (by rw [h]; simp)
  rw [show actualGrassmannianSplitCondition (chartProjection L).ker =
    Function.Bijective q from rfl, heq]
  exact (chartQuotient L).symm.bijective

private def chartRead (N : Submodule R (V × W)) (h : actualGrassmannianSplitCondition N) :
    W →ₗ[R] V :=
  (LinearEquiv.ofBijective (N.mkQ.comp (LinearMap.inl R V W)) h).symm.toLinearMap.comp
    (N.mkQ.comp (LinearMap.inr R V W))

private theorem chartRead_apply (N : Submodule R (V × W))
    (h : actualGrassmannianSplitCondition N) (w : W) :
    N.mkQ (chartRead N h w, 0) = N.mkQ (0, w) :=
  (LinearEquiv.ofBijective (N.mkQ.comp (LinearMap.inl R V W)) h).apply_symm_apply _

private theorem chartRead_chart (L : W →ₗ[R] V) :
    chartRead (chartProjection L).ker (chartCondition L) = L := by
  ext w
  have h := congrArg (chartQuotient L)
    (chartRead_apply (chartProjection L).ker (chartCondition L) w)
  simpa only [chartQuotient_apply, chartProjection_apply, map_zero, add_zero, zero_add] using h

private theorem chart_ker_read (N : Submodule R (V × W))
    (h : actualGrassmannianSplitCondition N) : (chartProjection (chartRead N h)).ker = N := by
  have hproj (z : V × W) : N.mkQ (chartProjection (chartRead N h) z, 0) = N.mkQ z := by
    rcases z with ⟨v, w⟩
    rw [chartProjection_apply]
    have hadd : (v + chartRead N h w, (0 : W)) =
        (v, 0) + (chartRead N h w, 0) := by simp
    rw [hadd, map_add, chartRead_apply N h]
    rw [← map_add]
    simp
  ext z
  constructor
  · intro hz
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change N.mkQ z = 0
    rw [← hproj z, LinearMap.mem_ker.mp hz]
    exact map_zero N.mkQ
  · intro hz
    apply LinearMap.mem_ker.mpr
    have hz' : N.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hz
    have hZero : N.mkQ (chartProjection (chartRead N h) z, 0) = 0 := (hproj z).trans hz'
    apply h.1
    change N.mkQ (chartProjection (chartRead N h) z, 0) = N.mkQ (0, 0)
    exact hZero.trans (map_zero N.mkQ).symm

/-- The actual submodule in a split quotient chart is the kernel of a unique matrix block. -/
def actualGrassmannianSplitSubmodules :
    (W →ₗ[R] V) ≃ {N : Submodule R (V × W) // actualGrassmannianSplitCondition N} where
  toFun L := ⟨(chartProjection L).ker, chartCondition L⟩
  invFun N := chartRead N.1 N.2
  left_inv := chartRead_chart
  right_inv N := Subtype.ext (chart_ker_read N.1 N.2)

end WP.AlgebraicGeometry
