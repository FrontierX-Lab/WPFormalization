import Papers.WP.Proof.Spectral.Classical.PantsSmallSpectrumNodalReduction
import Papers.WP.Proof.Spectral.Classical.ActualCyclicNodalLimit

/-! The exact pants dimension bound from the cyclic-separation property of its open regions. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar

/-- For two disjoint connected open regions, one of their images in the
actual ambient deck group is cyclic, including the trivial group. -/
def CyclicDeckSeparation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : Prop :=
  ∀ (U V : Set (ActualPDE.Surface Γ)), IsOpen U → IsOpen V → IsConnected U → IsConnected V →
    Disjoint U V → ∀ (x y : ℍ), OrbitSurface.projection Γ x ∈ U → OrbitSurface.projection Γ y ∈ V →
      (∃ g : SL(2, ℝ), componentGroup Γ U x = Subgroup.zpowers g) ∨
        (∃ g : SL(2, ℝ), componentGroup Γ V y = Subgroup.zpowers g)

/-- Cyclic separation is sufficient for the exact full-dimensional original
pants bound on the closed quotient operator. -/
theorem pants_small_spectrum_bound_of_cyclic_deck_separation
    (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hd : DiscreteTopology l.group) (hf : IsCancelSMul l.group ℍ) :
    let := hd
    let := hf
    ∀ (hGraph : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)),
      Nonempty (OrbitSurface Gamma ≃ₜ PantsInterior) → CyclicDeckSeparation l.group →
      extendedDimension (⨆ lam : {r : ℝ // r ≤ 1 / 4},
        eigenspace (ActualOperator.laplacian l.group hGraph) lam.val) ≤ 1 := by
  dsimp only
  intro hGraph hPants hCyclic
  let Γ := l.group
  let : DiscreteTopology Γ := hd
  let : IsCancelSMul Γ ℍ := hf
  apply pants_small_spectrum_bound_of_no_sign_change Gamma l hd hf hGraph hPants
  intro lam hLam u hu huReal
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ q
  let v : ActualPDE.Surface Γ → ℂ := (-1 : ℂ) • u
  have hvEq (s : ActualPDE.Surface Γ) : v s = -u s := by simp [v]
  have hv : ActualPDE.IsEigenSection Γ lam v := by
    refine ⟨smoothSquareIntegrable_smul Γ (-1) u hu.1, ?_⟩
    intro z
    change ActualPDE.positiveHyperbolicExpression Γ ((-1 : ℂ) • u) z =
      (lam : ℂ) * (((-1 : ℂ) • u) (OrbitSurface.projection Γ z))
    rw [positiveHyperbolicExpression_smul Γ (-1) u hu.1 z,hu.2 z, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring
  have hvReal (s : ActualPDE.Surface Γ) : (v s).im = 0 := by simp [hvEq,huReal]
  have hy : 0 < (v (OrbitSurface.projection Γ y)).re := by simpa [hvEq] using hq
  have hZ : (v (OrbitSurface.projection Γ x)).re < 0 := by simpa [hvEq] using hp
  let P : Set (ActualPDE.Surface Γ) := {s | 0 < (u s).re}
  let N : Set (ActualPDE.Surface Γ) := {s | 0 < (v s).re}
  let U := connectedComponentIn P (OrbitSurface.projection Γ x)
  let V := connectedComponentIn N (OrbitSurface.projection Γ y)
  have huCont := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by simp))
  have hvCont := actual_complex_surface_continuous Γ v (hv.1.1.of_le (by simp))
  have hP : IsOpen P := isOpen_lt continuous_const (Complex.continuous_re.comp huCont)
  have hN : IsOpen N := isOpen_lt continuous_const (Complex.continuous_re.comp hvCont)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hU : IsOpen U := hP.connectedComponentIn
  have hV : IsOpen V := hN.connectedComponentIn
  have hUC : IsConnected U := isConnected_connectedComponentIn_iff.mpr hp
  have hVC : IsConnected V := isConnected_connectedComponentIn_iff.mpr hy
  have hDisj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro s hsU hsV
    have hsPos : 0 < (u s).re := connectedComponentIn_subset P (OrbitSurface.projection Γ x) hsU
    have hsNeg : 0 < (v s).re := connectedComponentIn_subset N (OrbitSurface.projection Γ y) hsV
    rw [hvEq s,Complex.neg_re,neg_pos] at hsNeg
    exact lt_asymm hsPos hsNeg
  have hxU : OrbitSurface.projection Γ x ∈ U := mem_connectedComponentIn hp
  have hyV : OrbitSurface.projection Γ y ∈ V := mem_connectedComponentIn hy
  rcases hCyclic U V hU hV hUC hVC hDisj x y hxU hyV with ⟨g,hg⟩ | ⟨g,hg⟩
  · exact (not_lt_of_ge (actual_low_eigensection_no_sign_change_of_cyclic_positive_component
      Γ lam hLam u hu huReal x hp g hg _)) hq
  · exact (not_lt_of_ge (actual_low_eigensection_no_sign_change_of_cyclic_positive_component
      Γ lam hLam v hv hvReal y hy g hg _)) hZ

end WP.V5.Spectral.Classical
