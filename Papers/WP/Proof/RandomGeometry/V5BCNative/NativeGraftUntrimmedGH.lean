import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftedUntrimmedPacking
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeUntrimmedGHReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledPointed

/-! Failure of compact GH containment on every actual supported q-star graft,
with the original native quotient, physical area root, and untrimmed balls. -/

noncomputable section
set_option autoImplicit false
open Set Metric GromovHausdorff
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw

open Common VertexRoot GraftRealizationProposal RootForestGeometry InfiniteGraftBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint

/-- On the realized original infinite quotient, the actual graft gives
arbitrarily large unit-separated packings after rescaling. The same
original untrimmed native balls thus escape every compact GH family. -/
theorem actual_native_graft_untrimmed_gh_escape_compact (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d))
    (l : SL2Lift (Deck (actualGraftGroup R.atlas R.holonomy)))
    (C : Set GHSpace) (hC : IsCompact C) :
    let Γ := actualGraftGroup R.atlas R.holonomy
    let o := projection Γ (seedPoint d)
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ hL : 0 < L,
      nativeUntrimmedUnitBallGH Γ o L hL ∉ C := by
  let g := infiniteGraftedData d
  let G := R.regular.metric
  let Γ := actualGraftGroup R.atlas R.holonomy
  let o := projection Γ (seedPoint d)
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.orbitGeometry
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let e := liftEquiv Γ l
  let f := e.symm ∘ R.isometry
  have hRoot : R.isometry (graftedAreaRoot g G) = o := by
    have h := R.onPieces (Sum.inl g.mark.1) g.mark.2.2
    rw [R.atlas.root_chart,one_smul] at h
    exact h
  have hDist (u v : GraftedSurface g G) : dist (f u) (f v) = dist u v := by
    calc
      _ = quotientDistance Γ (e (f u)) (e (f v)) := lift_distance Γ l _ _
      _ = quotientDistance Γ (R.isometry u) (R.isometry v) := by
        simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
      _ = _ := by
        rw [←installed_dist_eq Γ R.orbitGeometry,R.isometry.dist_eq]
  have hPack (K : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4*a ≤ L →
      ∃ x : Fin K → SLQuotient Γ l,
        (∀ i, dist (x i) (e.symm o) ≤ 3*L/4) ∧ (∀ i j, i ≠ j → L ≤ dist (x i) (x j)) := by
    obtain ⟨a,ha,hp⟩ := actual_graft_untrimmed_leaf_packing d G K
    refine ⟨a,ha,?_⟩
    intro L hL hLarge
    obtain ⟨x,hNear,hSep⟩ := hp L hL hLarge
    have hRoot' : f (graftedAreaRoot g G) = e.symm o := congrArg e.symm hRoot
    refine ⟨fun i => f (x i),?_,?_⟩
    · intro i
      rw [←hRoot',hDist]
      exact hNear i
    · intro i j hij
      rw [hDist]
      exact hSep i j hij
  obtain ⟨L₀,hL₀,hEscape⟩ :=
    original_untrimmed_unit_balls_escape_compact_of_packings l.group (e.symm o) C hC hPack
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL hL
  rw [←actual_untrimmed_gh_eq_native Γ l o L hL]
  exact hEscape L hLL hL

/-- The specialization of the actual packing argument to each supported
sample of the original infinite q-star law. -/
theorem actual_qstar_sample_untrimmed_gh_escape_compact (R : SupportedRealizations) (d : SupportedSeed)
    (C : Set GHSpace) (hC : IsCompact C) :
    let Γ := seedNativeGroup R d
    let o := projection Γ (seedPoint d.val)
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ hL : 0 < L,
      nativeUntrimmedUnitBallGH Γ o L hL ∉ C :=
  actual_native_graft_untrimmed_gh_escape_compact d.val (R d) (seedNativeLift R d) C hC

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
