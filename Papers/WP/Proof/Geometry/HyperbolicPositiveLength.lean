import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.AxisClassification Axial.ParabolicDeformation

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The unit-interval inclusion has its actual variation equal to one. -/
theorem eVariationOn_unitInterval_val :
    eVariationOn (fun t : unitInterval => (t : ℝ)) univ = 1 := by
  have hm : MonotoneOn (fun t : unitInterval => (t : ℝ)) univ := fun _ _ _ _ h => h
  have him : (fun t : unitInterval => (t : ℝ)) '' univ = Icc (0 : ℝ) 1 := by
    ext x
    simp
  have h := eVariationOn.comp_eq_of_monotoneOn (id : ℝ → ℝ)
    (fun t : unitInterval => (t : ℝ)) hm
  rw [him, eVariationOn_id_Icc] at h
  simpa using h

/-- The actual high horizontal curve in the original quotient, with its
closure proved by the represented actual deck action. -/
def parabolicLoop (γ : Γ) (P : SL(2, ℝ)) (s : ℝ)
    (hA : ∀ z : ℍ, (γ : SL(2, ℝ)) • (P • z) = P • (unipotent s • z))
    (y : ℝ) (hy : 0 < y) : ClosedLoop (OrbitSurface Γ) where
  map := ⟨fun t => OrbitSurface.projection Γ (P • horizontal s y hy (t : ℝ)),
    (OrbitSurface.continuous_projection Γ).comp
      ((isometry_smul ℍ P).continuous.comp
        ((horizontal_lipschitz s y hy).continuous.comp continuous_subtype_val))⟩
  closed := by
    change OrbitSurface.projection Γ (P • horizontal s y hy 0) =
      OrbitSurface.projection Γ (P • horizontal s y hy 1)
    rw [horizontal_endpoints, ← hA]
    exact (OrbitSurface.projection_smul Γ γ _).symm

omit [IsCancelSMul Γ ℍ] in
/-- Its length is bounded using the original quotient distance and actual
variation, rather than an assigned height-dependent length. -/
theorem parabolicLoop_length_le (γ : Γ) (P : SL(2, ℝ)) (s : ℝ)
    (hA : ∀ z : ℍ, (γ : SL(2, ℝ)) • (P • z) = P • (unipotent s • z))
    (y : ℝ) (hy : 0 < y) :
    (parabolicLoop Γ γ P s hA y hy).length ≤ ENNReal.ofReal (|s| / y) := by
  let K : NNReal := ⟨|s| / y, div_nonneg (abs_nonneg _) hy.le⟩
  have hlip : LipschitzWith K (fun t : ℝ =>
      OrbitSurface.projection Γ (P • horizontal s y hy t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    calc
      dist (OrbitSurface.projection Γ (P • horizontal s y hy t))
          (OrbitSurface.projection Γ (P • horizontal s y hy u)) ≤
          dist (P • horizontal s y hy t) (P • horizontal s y hy u) :=
        OrbitSurface.dist_projection_le Γ _ _
      _ = dist (horizontal s y hy t) (horizontal s y hy u) := (isometry_smul ℍ P).dist_eq _ _
      _ ≤ (K : ℝ) * dist t u := horizontal_dist_le s y hy t u
  have hb := hlip.lipschitzOnWith.comp_eVariationOn_le
    (g := fun t : unitInterval => (t : ℝ)) (s := univ) (mapsTo_univ _ _)
  rw [eVariationOn_unitInterval_val, mul_one, ENNReal.coe_nnreal_eq] at hb
  exact hb

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every loop with this parabolic/central actual deck endpoint is literally
freely homotopic to each of the high horizontal loops. -/
theorem freelyHomotopic_parabolicLoop (f : ClosedLoop (OrbitSurface Γ))
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (P : SL(2, ℝ)) (s : ℝ)
    (hA : ∀ z : ℍ, (γ : SL(2, ℝ)) • (P • z) = P • (unipotent s • z))
    (y : ℝ) (hy : 0 < y) :
    f.FreelyHomotopic (parabolicLoop Γ γ P s hA y hy) := by
  refine ⟨{
    toFun := fun p => OrbitSurface.projection Γ (deformation P s y F p)
    continuous_toFun := (OrbitSurface.continuous_projection Γ).comp (deformation P s y F).continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro t
    rw [deformation_zero]
    exact congrFun hF t
  · intro t
    rw [deformation_one _ _ _ hy]
    rfl
  · intro r
    change OrbitSurface.projection Γ (deformation P s y F (r, 0)) =
      OrbitSurface.projection Γ (deformation P s y F (r, 1))
    rw [deformation_endpoints γ P s y hA F hγ]
    exact (OrbitSurface.projection_smul Γ γ _).symm

omit [IsCancelSMul Γ ℍ] in
/-- A trace-boundary deck class contains actual freely homotopic curves of
arbitrarily small original metric length. This includes the identity class. -/
theorem exists_arbitrarily_short_loop_of_abs_trace_eq_two
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (htrace : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ClosedLoop (OrbitSurface Γ), f.FreelyHomotopic g ∧ g.length < ENNReal.ofReal ε := by
  obtain ⟨P, s, hA⟩ := exists_unipotent_action_of_abs_trace_eq_two γ htrace
  let y : ℝ := |s| / ε + 1
  have hy : 0 < y := by dsimp [y]; positivity
  refine ⟨parabolicLoop Γ γ P s hA y hy,
    freelyHomotopic_parabolicLoop Γ f F hF γ hγ P s hA y hy, ?_⟩
  apply (parabolicLoop_length_le Γ γ P s hA y hy).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  rw [div_lt_iff₀ hy]
  dsimp [y]
  nlinarith only [div_mul_cancel₀ |s| hε.ne', hε]

omit [DiscreteTopology Γ] in
/-- Freeness of the actual SL action excludes all elliptic elements by the
proved actual upper-half-plane fixed point, with no torsion shortcut. -/
theorem abs_trace_ge_two (γ : Γ) : 2 ≤ |Matrix.trace (γ : SL(2, ℝ)).val| := by
  by_contra h
  obtain ⟨z, hz⟩ := exists_fixedPoint_of_abs_trace_lt_two γ (lt_of_not_ge h)
  have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul hz
  have ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2 := by
    rw [hγ]
    norm_num [Matrix.trace_fin_two]
  exact (not_lt_of_ge ht.ge) (lt_of_not_ge h)

/-- The ORIGINAL PositiveHomotopyLength condition forces the actual deck
endpoint to be hyperbolic. Simplicity, finite area and compactness are not used. -/
theorem hyperbolic_of_positiveHomotopyLength
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.PositiveHomotopyLength)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  obtain ⟨ε, hε, hlower⟩ := hf
  have ht := abs_trace_ge_two Γ γ
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact hlt
  · obtain ⟨g, hfg, hlen⟩ := exists_arbitrarily_short_loop_of_abs_trace_eq_two
      Γ f F hF γ hγ heq.symm ε hε
    exact False.elim ((not_lt_of_ge (hlower g (Or.inl hfg))) hlen)

/-- Exact actual-loop characterization of the original metric condition,
independent of the choice of lift or deck endpoint. -/
theorem positiveHomotopyLength_iff_hyperbolic
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    f.PositiveHomotopyLength ↔ 2 < |Matrix.trace (γ : SL(2, ℝ)).val| :=
  ⟨fun h => hyperbolic_of_positiveHomotopyLength Γ f h F hF γ hγ,
    positiveHomotopyLength_of_hyperbolic_lift Γ f F hF γ hγ⟩

/-- PositiveHomotopyLength yields an actual hyperbolic endpoint and actual
lift, with both existential data constructed from the original loop. -/
theorem exists_hyperbolic_deck_lift_of_positiveHomotopyLength
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.PositiveHomotopyLength) :
    ∃ F : C(unitInterval, ℍ), ∃ γ : Γ, OrbitSurface.projection Γ ∘ F = f.map ∧
      F 1 = (γ : SL(2, ℝ)) • F 0 ∧ 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  obtain ⟨F, γ, hF, hγ⟩ := exists_deck_lift Γ f
  exact ⟨F, γ, hF, hγ, hyperbolic_of_positiveHomotopyLength Γ f hf F hF γ hγ⟩

end WP.Geometry.HyperbolicModel.FreeLoops
