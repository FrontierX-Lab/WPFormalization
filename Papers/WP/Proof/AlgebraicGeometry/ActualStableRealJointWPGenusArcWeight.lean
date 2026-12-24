import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusArc

/-! Area and the cotangent reading on an arbitrary normalized arc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped ContDiff Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]


open Deligne Surface WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence WP.AlgebraicGeometry.CurveGenus
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F : StableMarkedCurveFamily k₀ g (n + 1)} [Smooth F.prestable.projection]
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

theorem arc_weight (U : UniformizesCurves hr) (m : retainedCurve hr F ⟶ C)
    (A : AtMark F) (l : Retained.Chart F 0) (r : unit k₀ ≅ markedCotangent F 0)
    (D : Disk C.prestable.projection) {a : ℂ} {t f : ℂ → ℂ} (ht : t 0 = 0)
    (ha : AnalyticAt ℂ t 0) (hc : a * A.frameValue l r * deriv t 0 = 1)
    (hf : AnalyticAt ℂ f 0) (hz : f 0 ∈ ball (0 : ℂ) D.r)
    (ho : ∀ i, D.point (f 0) ≠ C.prestable.marks i)
    (he : ∀ᶠ w in 𝓝 0, A.D.point (t w) ≫ m.iso.hom = D.point (f w)) :
    a * deriv f 0 ≠ 0 ∧ cotangentWeight hr U r =
      Complex.normSq ((a * deriv f 0)⁻¹) / (2 * Real.exp (hyperbolicLog hr U D (f 0))) := by
  let B := D.along m.symm
  have h₀ : (0 : ℂ) ∈ ball 0 A.D.r := mem_ball_self A.D.pos
  have h' : ∀ᶠ w in 𝓝 0, A.D.point (t w) = B.point (f w) := by
    filter_upwards [he] with w hw
    rw [Disk.along_point,← hw,Category.assoc]
    change _ = _ ≫ m.iso.hom ≫ m.iso.inv
    rw [Iso.hom_inv_id,Category.comp_id]
  have h : A.D.point 0 = B.point (f 0) := by
    have e := h'.self_of_nhds
    rwa [ht] at e
  have h₁ : (0 : ℂ) ∈ A.D.overlap B := ⟨h₀,_,hz,h⟩
  let u := A.D.transfer B
  have hu : u 0 = f 0 := A.D.transfer_eq B h₀ hz h
  have h₂ : ∀ i, D.point (u 0) ≠ C.prestable.marks i := hu.symm ▸ ho
  have h₃ := hyperbolic_change hr U U (C := retainedCurve hr F) (C' := C) A.D D
    m.symm h₁ h₂
  change Real.exp (A.logArea hr U) = Real.exp (hyperbolicLog hr U D (u 0)) *
    Complex.normSq (deriv u 0) at h₃
  rw [hu] at h₃
  have hv : u ∘ t =ᶠ[𝓝 0] f := by
    filter_upwards [h',ha.continuousAt.eventually
      (isOpen_ball.eventually_mem (show t 0 ∈ ball 0 A.D.r by rwa [ht])),hf.continuousAt.eventually
      (isOpen_ball.eventually_mem hz)] with w hw hw' hw''
    exact A.D.transfer_eq B hw' hw'' hw
  have h₄ : DifferentiableAt ℂ u (t 0) := by
    rw [ht]
    exact (A.D.transfer_analytic B h₁).differentiableAt
  have hd := hv.deriv_eq
  rw [deriv_comp 0 h₄ ha.differentiableAt,ht] at hd
  have hn : deriv u 0 ≠ 0 := disk_deriv A.D B h₁
  have hp : a * deriv f 0 * A.frameValue l r = deriv u 0 := by
    rw [← hd]
    linear_combination (deriv u 0) * hc
  have hh := left_ne_zero_of_mul (hp.trans_ne hn)
  refine ⟨hh,?_⟩
  rw [any_weight hr U U r A l,AtMark.weight,h₃]
  have hs : A.frameValue l r = (a * deriv f 0)⁻¹ * deriv u 0 := by
    rw [← hp,inv_mul_cancel_left₀ hh]
  rw [hs,Complex.normSq_mul]
  have hpos := (Complex.normSq_pos.mpr hn).ne'
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
