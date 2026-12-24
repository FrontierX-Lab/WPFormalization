import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneExcision

/-! Compute the degree on a curve by isolating the single zero of a section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


open WP.Geometry.Cohomology WP.External.TopPairing
variable {I A : Type} {d : ℕ} {C : Cover ι}
    {S : OpenSmoothChartArrows I A (RealModel d)}


namespace Parametrization

variable (P : Parametrization C S)


open Collision Collision.Weight
variable {L : OpenComplexLineFrames S}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection S L)


theorem unit_reading (i : ι)
    (hw : C.weight i i =ᶠ[𝓝 (0 : ℂ)] 1)
    (ha : AnalyticAt ℂ (s.coord (P.index i) ∘ P.param i) 0)
    (hz : s.coord (P.index i) (P.param i 0) = 0)
    (hd : deriv (s.coord (P.index i) ∘ P.param i) 0 ≠ 0)
    (hn : ∀ z ∈ tsupport (C.weight i i), s.coord (P.index i) (P.param i z) = 0 → z = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z, C.weight i i z * P.reading w s D ε i z) = 1 := by
  let U := {z | C.weight i i z = 1}
  have hu : U ∈ 𝓝 (0 : ℂ) := hw
  obtain ⟨r,hr,hh,_,ht⟩ := w.transverse s D hu (P.smooth i).contDiffOn
    (P.lands i 0) ha hz hd
  have he := P.excise w s D i (U := ball 0 r) isOpen_ball
    (fun _ h => hh (ball_subset_closedBall h))
    (fun z h hs => by rw [hn z h hs]; exact mem_ball_self hr)
  filter_upwards [ht,he] with ε hε he'
  exact he'.trans hε.2

theorem empty_reading (i : ι)
    (hn : ∀ z ∈ tsupport (C.weight i i), s.coord (P.index i) (P.param i z) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z, C.weight i i z * P.reading w s D ε i z) = 0 := by
  filter_upwards [P.excise w s D i isOpen_empty (fun z hz => hz.elim)
    (fun z h hs => (hn z h hs).elim)] with ε hε
  rw [hε,setIntegral_empty]

include w in
theorem simple_count (hits : Finset ι)
    (hw : ∀ i ∈ hits, C.weight i i =ᶠ[𝓝 (0 : ℂ)] 1)
    (ha : ∀ i ∈ hits, AnalyticAt ℂ (s.coord (P.index i) ∘ P.param i) 0)
    (hz : ∀ i ∈ hits, s.coord (P.index i) (P.param i 0) = 0)
    (hd : ∀ i ∈ hits, deriv (s.coord (P.index i) ∘ P.param i) 0 ≠ 0)
    (hn : ∀ i z, z ∈ tsupport (C.weight i i) →
      s.coord (P.index i) (P.param i z) = 0 → i ∈ hits ∧ z = 0) :
    P.degree D = hits.card := by
  classical
  have ht (i) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z, C.weight i i z * P.reading w s D ε i z) =
      if i ∈ hits then 1 else 0 := by
    by_cases h : i ∈ hits
    · rw [ite_eq_left h]
      exact P.unit_reading w s D i (hw _ h) (ha _ h) (hz _ h) (hd _ h)
        (fun z h hs => (hn i z h hs).2)
    rw [ite_eq_right h]
    exact P.empty_reading w s D i (fun z h' hs => h (hn i z h' hs).1)
  obtain ⟨ε,hε⟩ := (eventually_all.mpr ht).exists
  rw [P.degree_eq D (w.nearZero s D ε),P.degree_read,Cover.integral]
  refine (Finset.sum_congr rfl fun i _ => hε i).trans ?_
  rw [← Finset.sum_filter]
  simp

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
