import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeBasis

/-! Analytic coordinates extending the prescribed node parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Filter
open scoped _root_.Topology

variable {d : ℕ} {x : Model d} {I : Type} {U : Set (Model d)}

theorem Parameters.coordinates [Finite I] (P : Parameters d x I U) :
    ∃ (e : I ↪ Fin d) (c : Model d → Model d), AnalyticAt ℂ c x ∧
      (∀ i z, c z (e i) = P.f i z) ∧ c x = 0 ∧
        ∃ E : Model d ≃L[ℂ] Model d, HasFDerivAt c E.toContinuousLinearMap x := by
  classical
  obtain ⟨e,b,hb⟩ := P.basis
  have h (j : Fin d) : ∃ g : Model d → ℂ, AnalyticAt ℂ g x ∧
      (∀ i, e i = j → ∀ z, g z = P.f i z) ∧ g x = 0 ∧ HasFDerivAt g (b j) x := by
    by_cases he : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := he
      refine ⟨P.f i,P.analytic i,?_,P.center i,?_⟩
      · intro l hl
        rw [e.injective hl]
        exact fun _ => rfl
      · rw [hb]
        exact (P.analytic i).differentiableAt.hasFDerivAt
    · exact ⟨fun z => b j z - b j x,((b j).analyticAt x).sub analyticAt_const,
        fun i h' => (he ⟨i,h'⟩).elim,sub_self _,(b j).hasFDerivAt.sub_const _⟩
  choose g ha hg hz hd using h
  obtain ⟨E,hE⟩ := coframe b
  refine ⟨e,fun z j => g j z,analyticAt_pi_iff.mpr ha,fun i => hg _ i rfl,
    funext hz,E,?_⟩
  have h' : E.toContinuousLinearMap = ContinuousLinearMap.pi b :=
    ContinuousLinearMap.ext fun z => funext (hE z)
  rw [h']
  exact hasFDerivAt_pi.mpr hd


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
