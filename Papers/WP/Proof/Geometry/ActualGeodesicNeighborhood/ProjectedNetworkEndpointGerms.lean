import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkDartRails

/-! The projected original side strips agree on whole endpoint
neighborhoods with their actual vertex rail coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)

def originalDartRailTravel (d : NetworkDart N) (s : I) :
    Icc (0 : ℝ) (N.finish d.1-N.start d.1) :=
  unitIntervalArclength (N.finish d.1-N.start d.1) (sub_pos.mpr (N.interval_pos d.1))
    (originalDartForwardCoordinate d.2 s)

private theorem originalDartRailTravel_initial (d : NetworkDart N) :
    originalDartRailTravel d ((originalDartForwardCoordinate d.2).symm 0) =
      ⟨0,le_rfl,sub_nonneg.mpr (N.interval_pos d.1).le⟩ := by
  unfold originalDartRailTravel
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (mul_zero _)

private theorem originalDartRailTravel_terminal (d : NetworkDart N) :
    originalDartRailTravel d ((originalDartForwardCoordinate d.2).symm 1) =
      ⟨N.finish d.1-N.start d.1,sub_nonneg.mpr (N.interval_pos d.1).le,le_rfl⟩ := by
  unfold originalDartRailTravel
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (mul_one _)

private theorem originalDartRailRadius_zero (d : NetworkDart N) (ε : ℝ) :
    originalDartRailRadius d ε 0 = 0 := by
  change dartSignedRadius (!d.2) (ε*0) = 0
  cases d.2 <;> simp [dartSignedRadius]

private theorem originalDartRailRadius_signed (d : NetworkDart N) (ε : ℝ) (r : I) :
    dartSignedRadius (!d.2) (originalDartRailRadius d ε r) = ε*r.val := by
  change dartSignedRadius (!d.2) (dartSignedRadius (!d.2) (ε*r.val)) = _
  cases d.2 <;> simp [dartSignedRadius]

variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

/-- The two signed strips retain their exact initial vertex formulas
near the initial end of the common original directed edge. -/
theorem projectedNetworkDartRail_initial_germ (d : NetworkDart N) :
    let L := C (dartStart N (d.1,false)) (N.start_vertex d.1)
    let i := (G d.1).initial
    ∀ᶠ p : I × I in 𝓝 ((originalDartForwardCoordinate d.2).symm 0,(0 : I)),
      let s := kleinRayCoordinate (klein L.center) (angle _ (L.dart i))
        (klein (L.lift i (originalDartRailTravel d p.1).val))
      let z := L.railPoint i d.2 s (ε/2*p.2.val)
      z ∈ L.chart.target ∧ projectedNetworkDartRail G ε hε hWidth d p = L.chart.symm z := by
  let L := C (dartStart N (d.1,false)) (N.start_vertex d.1)
  let i := (G d.1).initial
  let p₀ : I × I := ((originalDartForwardCoordinate d.2).symm 0,0)
  let raw : I × I → ℝ × ℝ := fun p =>
    ((originalDartRailCoordinate G d p.1).val,originalDartRailRadius d (ε/2) p.2)
  have hRaw : Continuous raw :=
    ((continuous_subtype_val.comp (originalDartRailCoordinate G d).continuous).comp continuous_fst).prodMk
      ((originalDartRailRadius d (ε/2)).continuous.comp continuous_snd)
  have hAt : raw p₀ = (0,0) := by
    apply Prod.ext
    · change ((G d.1).parameter (originalDartRailTravel d p₀.1)).val = 0
      rw [originalDartRailTravel_initial,(G d.1).parameter_zero]
      rfl
    · exact originalDartRailRadius_zero d (ε/2)
  have hNear := (hRaw.continuousAt (x := p₀)).tendsto
  rw [hAt] at hNear
  have hProjected : ∀ᶠ p in 𝓝 p₀, ∀ t, ((G d.1).parameter t).val = (raw p).1 →
      (G d.1).strip (!d.2) (raw p) = L.railPoint i (!(!d.2))
        (kleinRayCoordinate (klein L.center) (angle _ (L.dart i)) (klein (L.lift i t.val)))
        (dartSignedRadius (!d.2) (raw p).2) :=
    hNear.eventually ((G d.1).initial_germ (!d.2))
  let tRaw (p : I × I) := (originalDartRailTravel d p.1).val
  let S (p : I × I) :=
    (kleinRayCoordinate (klein L.center) (angle _ (L.dart i)) (klein (L.lift i (tRaw p))),
      ε/2*p.2.val)
  have hT : Continuous tRaw := continuous_subtype_val.comp
    (((unitIntervalArclength _ (sub_pos.mpr (N.interval_pos d.1))).continuous.comp
      (originalDartForwardCoordinate d.2).continuous).comp continuous_fst)
  have hS : Continuous S := ((kleinRayCoordinate_contDiff _ _).continuous.comp
    (continuous_klein.comp ((L.lift_isometry i).continuous.comp hT))).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hS₀ : S p₀ = (0,0) := by
    apply Prod.ext
    · change kleinRayCoordinate (klein L.center) (angle _ (L.dart i))
          (klein (L.lift i (originalDartRailTravel d p₀.1).val)) = 0
      rw [originalDartRailTravel_initial]
      change kleinRayCoordinate (klein L.center) (angle _ (L.dart i)) (klein (L.lift i 0)) = 0
      rw [L.lift_zero]
      simp [kleinRayCoordinate]
    · simp [S,p₀]
  have hSN := (hS.continuousAt (x := p₀)).tendsto
  rw [hS₀] at hSN
  have hInTarget : ∀ᶠ p in 𝓝 p₀, L.railPoint i d.2 (S p).1 (S p).2 ∈ L.chart.target :=
    hSN.eventually (L.railPoint_eventually_mem_target i d.2)
  filter_upwards [hProjected,hInTarget] with p hp hpT
  refine ⟨hpT,?_⟩
  have hF := hp (originalDartRailTravel d p.1) rfl
  rw [Bool.not_not,originalDartRailRadius_signed] at hF
  exact projectedKleinRail_eq_vertexChart _ L p _ hpT hF

/-- The two signed strips retain their exact terminal vertex formulas
near the terminal end of the common original directed edge. -/
theorem projectedNetworkDartRail_terminal_germ (d : NetworkDart N) :
    let L := C (dartStart N (d.1,true)) (N.finish_vertex d.1)
    let j := (G d.1).terminal
    ∀ᶠ p : I × I in 𝓝 ((originalDartForwardCoordinate d.2).symm 1,(0 : I)),
      let s := kleinRayCoordinate (klein L.center) (angle _ (L.dart j))
        (klein (L.lift j ((N.finish d.1-N.start d.1)-(originalDartRailTravel d p.1).val)))
      let z := L.railPoint j (!d.2) s (ε/2*p.2.val)
      z ∈ L.chart.target ∧ projectedNetworkDartRail G ε hε hWidth d p = L.chart.symm z := by
  let L := C (dartStart N (d.1,true)) (N.finish_vertex d.1)
  let j := (G d.1).terminal
  let p₁ : I × I := ((originalDartForwardCoordinate d.2).symm 1,0)
  let raw : I × I → ℝ × ℝ := fun p =>
    ((originalDartRailCoordinate G d p.1).val,originalDartRailRadius d (ε/2) p.2)
  have hRaw : Continuous raw :=
    ((continuous_subtype_val.comp (originalDartRailCoordinate G d).continuous).comp continuous_fst).prodMk
      ((originalDartRailRadius d (ε/2)).continuous.comp continuous_snd)
  have hAt : raw p₁ = (1,0) := by
    apply Prod.ext
    · change ((G d.1).parameter (originalDartRailTravel d p₁.1)).val = 1
      rw [originalDartRailTravel_terminal,(G d.1).parameter_one]
      rfl
    · exact originalDartRailRadius_zero d (ε/2)
  have hNear := (hRaw.continuousAt (x := p₁)).tendsto
  rw [hAt] at hNear
  let T (p : I × I) := (N.finish d.1-N.start d.1)-(originalDartRailTravel d p.1).val
  have hProjected : ∀ᶠ p in 𝓝 p₁, ∀ t, ((G d.1).parameter t).val = (raw p).1 →
      (G d.1).strip (!d.2) (raw p) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((G d.1).transition : SL(2, ℝ)))
          (L.railPoint j (!d.2)
            (kleinRayCoordinate (klein L.center) (angle _ (L.dart j))
              (klein (L.lift j ((N.finish d.1-N.start d.1)-t.val))))
            (dartSignedRadius (!d.2) (raw p).2)) :=
    hNear.eventually ((G d.1).terminal_germ (!d.2))
  let S (p : I × I) :=
    (kleinRayCoordinate (klein L.center) (angle _ (L.dart j)) (klein (L.lift j (T p))),
      ε/2*p.2.val)
  have hT : Continuous T := continuous_const.sub (continuous_subtype_val.comp
    (((unitIntervalArclength _ (sub_pos.mpr (N.interval_pos d.1))).continuous.comp
      (originalDartForwardCoordinate d.2).continuous).comp continuous_fst))
  have hS : Continuous S := ((kleinRayCoordinate_contDiff _ _).continuous.comp
    (continuous_klein.comp ((L.lift_isometry j).continuous.comp hT))).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hS₁ : S p₁ = (0,0) := by
    apply Prod.ext
    · change kleinRayCoordinate (klein L.center) (angle _ (L.dart j)) (klein (L.lift j (T p₁))) = 0
      unfold T
      rw [originalDartRailTravel_terminal]
      change kleinRayCoordinate (klein L.center) (angle _ (L.dart j))
        (klein (L.lift j (_-_))) = 0
      rw [sub_self,L.lift_zero]
      simp [kleinRayCoordinate]
    · simp [S,p₁]
  have hSN := (hS.continuousAt (x := p₁)).tendsto
  rw [hS₁] at hSN
  have hInTarget : ∀ᶠ p in 𝓝 p₁, L.railPoint j (!d.2) (S p).1 (S p).2 ∈ L.chart.target :=
    hSN.eventually (L.railPoint_eventually_mem_target j (!d.2))
  filter_upwards [hProjected,hInTarget] with p hp hpT
  refine ⟨hpT,?_⟩
  have hF := hp (originalDartRailTravel d p.1) rfl
  rw [originalDartRailRadius_signed] at hF
  exact projectedKleinRail_eq_deck_vertexChart _ L (G d.1).transition p _ hpT hF

end WP.V5.Stage1.GeodesicNeighborhood
