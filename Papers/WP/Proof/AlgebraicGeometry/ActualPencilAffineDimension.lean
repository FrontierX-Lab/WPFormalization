import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Ideal.GoingUp

/-! Both chart algebras are finite over the polynomial line and contain it
faithfully. In particular the prescribed two-chart curve has dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Order Polynomial Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] [Finite ι]
    {g : A} {x : ι → A} (b : Basis (ι × ℕ) K A) (hb : ∀ i n, b (i, n) = x i * g ^ n)

include b hb in
private theorem poly_finite :
    letI := (aeval (R := K) g).toRingHom.toAlgebra
    Module.Finite (Polynomial K) A := by
  let _ := (aeval (R := K) g).toRingHom.toAlgebra
  let P := Submodule.span (Polynomial K) (Set.range x)
  have h : ⊤ ≤ P.restrictScalars K := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, n⟩, rfl⟩
    change b (i, n) ∈ P
    have he : b (i, n) = (X ^ n : Polynomial K) • x i := by
      rw [hb, Algebra.smul_def]
      change x i * g ^ n = aeval g (X ^ n : Polynomial K) * x i
      rw [map_pow, aeval_X, mul_comm]
    rw [he]
    exact P.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have ht : P = ⊤ := top_unique fun z _ => h (Submodule.mem_top : z ∈ ⊤)
  exact ⟨ht ▸ (show P.FG from Submodule.fg_span (Set.finite_range _))⟩

omit [Finite ι] in
include b hb in
private theorem poly_injective (o : ι) (h₀ : x o = 1) :
    Function.Injective (aeval (R := K) g) := by
  apply LinearMap.injective_of_linearIndependent (basisMonomials K).span_eq
    (f := (aeval g).toLinearMap)
  have h : (aeval g).toLinearMap ∘ basisMonomials K = b ∘ fun n : ℕ => (o, n) := by
    funext n
    rw [Function.comp_apply, Function.comp_apply, coe_basisMonomials, hb, h₀, one_mul]
    change aeval g (monomial n 1 : Polynomial K) = g ^ n
    rw [← X_pow_eq_monomial, map_pow, aeval_X]
  rw [h]
  exact b.linearIndependent.comp _ (fun _ _ he => congrArg Prod.snd he)

include b hb in
private theorem chart_dim (o : ι) (h₀ : x o = 1) : ringKrullDim A = 1 := by
  let f := (aeval (R := K) g).toRingHom
  let _ := f.toAlgebra
  let _ : Module.Finite (Polynomial K) A := poly_finite b hb
  have hi : f.IsIntegral := fun a => Algebra.IsIntegral.isIntegral (R := Polynomial K) a
  have hK := IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial K) (Polynomial.not_isField K)
  apply le_antisymm
  · apply le_trans _ hK.le
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    intro p q hpq
    have : p.asIdeal.IsPrime := p.isPrime
    exact Ideal.IsIntegral.under_lt_under (R := Polynomial K) hpq
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    apply actualScheme_oneLeDimension_of_specializingSurj (Spec.map (CommRingCat.ofHom f))
      (hi.comap_surjective (poly_injective b hb o h₀))
      (PrimeSpectrum.isClosedMap_comap_of_isIntegral f hi).specializingMap
    exact hK.ge.trans_eq (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Coordinates X} {m r : ℕ}

private theorem scheme_order (Y : Scheme.{0}) :
    topologicalKrullDim Y = krullDim Y :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

private theorem from_chart {U : X.Opens}
    {t : Γ(X, U)} {v : ι → Γ(X, U)} (o : ι) (ho : v o = 1) (B : ChartBasis q t v) :
    krullDim (Spec Γ(X, U)) = 1 := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  obtain ⟨c, hc⟩ := B
  rw [← scheme_order]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(X, U))).trans
    (chart_dim c hc o ho)

private theorem chart_upper {U : X.Opens} (h : IsAffineOpen U)
    (hD : krullDim (Spec Γ(X, U)) = 1) (z : X) (hz : z ∈ U) :
    (↑(Order.coheight z) : WithBot ℕ∞) ≤ 1 := by
  rw [← h.opensRange_fromSpec] at hz
  obtain ⟨p, rfl⟩ := hz
  rw [coheight_eq_of_isOpenImmersion h.fromSpec]
  exact (Order.coheight_le_krullDim p).trans_eq hD

theorem AffineFrame.dimension (B : AffineFrame q C (weight m r) none) :
    topologicalKrullDim X = 1 := by
  have hU := from_chart none B.unitU B.basisU
  have hV := from_chart none B.unitV B.basisV
  rw [scheme_order, Order.krullDim_eq_iSup_coheight]
  apply le_antisymm
  · apply iSup_le
    intro z
    have hz : z ∈ C.U ⊔ C.V := C.cover.symm ▸ TopologicalSpace.Opens.mem_top z
    exact hz.elim (chart_upper C.affineU hU z) (chart_upper C.affineV hV z)
  · apply hU.ge.trans
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro p
    rw [← coheight_eq_of_isOpenImmersion C.affineU.fromSpec (x := p)]
    exact le_iSup (fun z => (↑(Order.coheight z) : WithBot ℕ∞)) (C.affineU.fromSpec p)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
