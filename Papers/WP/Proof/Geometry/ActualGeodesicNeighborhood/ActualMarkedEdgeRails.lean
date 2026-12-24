import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdgeContinuousRails
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DartRibbonParameters
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TwoSidedDartRibbonGerms

/-! The actual geometric rails are indexed by the original edge and its
two orientations, with the exact original affine zero-level parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}

/-- Both whole signed strips of one original marked edge. Its two
endpoint germs use the chosen actual charts of those original vertices. -/
structure ActualMarkedEdgeRails (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b) where
  initial : Fin C₀.n
  terminal : Fin C₁.n
  initial_dart : (C₀.dart initial).val = (e,false)
  terminal_dart : (C₁.dart terminal).val = (e,true)
  transition : Γ
  transition_eq (t : ℝ) :
    transition • C₁.lift terminal ((N.finish e-N.start e)-t) = C₀.lift initial t
  parameter : Icc (0 : ℝ) (N.finish e-N.start e) ≃ₜ I
  parameter_zero : parameter ⟨0,le_rfl,sub_nonneg.mpr (N.interval_pos e).le⟩ = 0
  parameter_one : parameter ⟨N.finish e-N.start e,sub_nonneg.mpr (N.interval_pos e).le,le_rfl⟩ = 1
  strip : Bool → C(ℝ × ℝ,ℂ)
  frame : ℂ ≃ₜ (ℝ × ℝ)
  frame_floor (t) : frame (klein (C₀.lift initial t.val)) = ((parameter t).val,0)
  strip_floor (side t) : strip side ((parameter t).val,0) = klein (C₀.lift initial t.val)
  initial_germ (side : Bool) : ∀ᶠ q in 𝓝 ((0 : ℝ),(0 : ℝ)),
    ∀ t, (parameter t).val = q.1 →
      strip side q = C₀.railPoint initial (!side)
        (kleinRayCoordinate (klein C₀.center) (a (C₀.dart initial)) (klein (C₀.lift initial t.val)))
        (dartSignedRadius side q.2)
  terminal_germ (side : Bool) : ∀ᶠ q in 𝓝 ((1 : ℝ),(0 : ℝ)),
    ∀ t, (parameter t).val = q.1 →
      strip side q = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (transition : SL(2, ℝ)))
        (C₁.railPoint terminal side
          (kleinRayCoordinate (klein C₁.center) (b (C₁.dart terminal))
            (klein (C₁.lift terminal ((N.finish e-N.start e)-t.val))))
          (dartSignedRadius side q.2))
  interior_chart (side : Bool) (s : I) (h₀ : 0 < s.val) (h₁ : s.val < 1) :
    ∃ (K : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (s.val,0) ∈ K.source ∧
      (K : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (s.val,(0 : ℝ))] (fun q => frame (strip side q)) ∧
      HasStrictFDerivAt (fun q => frame (strip side q)) M (s.val,0) ∧ 0 < (M (0,1)).2

theorem exists_actual_marked_edge_rails_with_affine_frame (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b) :
    ∃ G : ActualMarkedEdgeRails (R := R) e a b C₀ C₁,
      ∃ hAB : klein C₀.center ≠ klein (C₀.lift G.initial (N.finish e-N.start e)),
        G.frame = kleinOrientedEdgeFrame (klein C₀.center)
          (klein (C₀.lift G.initial (N.finish e-N.start e))) hAB := by
  obtain ⟨i,j,γ,P,hi,hj,hγ,h₀,h₁,hP⟩ := exists_actual_edge_endpoint_charts N R e a b C₀ C₁
  obtain ⟨F,J,hAff,hJ,hF,hLeft,hRight,hInterior⟩ :=
    exists_actual_edge_rails_with_interior_affine_charts N R e a b C₀ C₁ i j γ hγ P hP
  let G : ActualMarkedEdgeRails (R := R) e a b C₀ C₁ := {
    initial := i
    terminal := j
    initial_dart := hi
    terminal_dart := hj
    transition := γ
    transition_eq := hγ
    parameter := P
    parameter_zero := h₀
    parameter_one := h₁
    strip := F
    frame := J
    frame_floor := hJ
    strip_floor := hF
    initial_germ := hLeft
    terminal_germ := hRight
    interior_chart := hInterior }
  exact ⟨G,hAff⟩

/-- The original marked rails on both sides of each written edge. -/
theorem exists_actual_marked_edge_rails (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b) :
    Nonempty (ActualMarkedEdgeRails (R := R) e a b C₀ C₁) := by
  obtain ⟨G,_⟩ := exists_actual_marked_edge_rails_with_affine_frame e a b C₀ C₁
  exact ⟨G⟩

namespace ActualMarkedEdgeRails

variable {e : N.Edge} {a : DartAt N (dartStart N (e,false)) → ℝ}
variable {b : DartAt N (dartStart N (e,true)) → ℝ}
variable {C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a}
variable {C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b}
variable (G : ActualMarkedEdgeRails (R := R) e a b C₀ C₁)

/-- The exact geometric rail coordinates for each written dart. -/
def dartCoordinate (backward : Bool) : I ≃ₜ I :=
  (originalDartForwardCoordinate backward).trans
    ((unitIntervalArclength (N.finish e-N.start e) (sub_pos.mpr (N.interval_pos e))).trans G.parameter)

/-- The lifted zero rail in the common chart projects to the original
literal oriented dart point. -/
theorem strip_floor_projects (backward : Bool) (s : I) :
    ∃ z : ℍ, G.strip (!backward) ((G.dartCoordinate backward s).val,0) = klein z ∧
      OrbitSurface.projection Γ z = dartPoint N ((e,backward),s) := by
  let t := unitIntervalArclength (N.finish e-N.start e) (sub_pos.mpr (N.interval_pos e))
    (originalDartForwardCoordinate backward s)
  refine ⟨C₀.lift G.initial t.val,G.strip_floor _ t,?_⟩
  rw [C₀.lift_projection,G.initial_dart]
  change N.curve e (N.start e + t.val) = N.curve e (dartParameter N (e,backward) s)
  rw [originalDartForwardCoordinate_parameter]
  rfl

theorem frame_strip_zero (side : Bool) (s : I) :
    G.frame (G.strip side (s.val,0)) = (s.val,0) := by
  let t := G.parameter.symm s
  have ht : (G.parameter t).val = s.val := congrArg Subtype.val (G.parameter.apply_symm_apply s)
  rw [←ht,G.strip_floor,G.frame_floor]

/-- The two strips satisfy local separation and coverage in the common
actual affine chart. The strict sides are disjoint off the original line. -/
theorem interior_germ (s : I) (h₀ : 0 < s.val) (h₁ : s.val < 1) :
    let F (b : Bool) (p : ℝ × ℝ) := G.frame (G.strip b p)
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧ (s.val,0) ∈ S ∧
      (∀ b p, p ∈ S → signedDartSide b p.2 → signedDartSide b (F b p).2) ∧
      (∀ b c p q, p ∈ S → q ∈ S → signedDartSide b p.2 → signedDartSide c q.2 →
        F b p = F c q → b = c ∧ p = q) ∧
      ∀ W : Set (ℝ × ℝ), IsOpen W → (s.val,0) ∈ W →
        ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (s.val,0) ∈ V ∧
          V ⊆ F true '' (S ∩ W ∩ {p | 0 ≤ p.2}) ∪ F false '' (S ∩ W ∩ {p | p.2 ≤ 0}) := by
  apply exists_two_sided_dart_ribbon_germ _ s.val
  · intro b
    filter_upwards [Ioo_mem_nhds h₀ h₁] with t ht
    let u : I := ⟨t,ht.1.le,ht.2.le⟩
    exact G.frame_strip_zero b u
  · intro b
    exact G.interior_chart b s h₀ h₁

end ActualMarkedEdgeRails
end WP.V5.Stage1.GeodesicNeighborhood
