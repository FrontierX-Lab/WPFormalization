import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualMarkedEdgeRails

/-! Near a transverse crossing in an actual affine rail chart, each
sufficiently narrow fixed-level rail intersects the transverse line at most once. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel

/-- A positive strict longitudinal derivative gives a single horizontal
monotonicity window for every sufficiently small transverse level. -/
theorem strictMonoOn_horizontal_sections_of_hasStrictFDerivAt
    (f : ℝ × ℝ → ℝ) (s : ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (hD : HasStrictFDerivAt f D (s, 0)) (hPos : 0 < D (1, 0)) :
    ∃ ε > 0, ∀ r ∈ Ioo (-ε) ε,
      StrictMonoOn (fun u => f (u,r)) (Ioo (s-ε) (s+ε)) := by
  have hLinear := hD.isLittleO.bound (half_pos hPos)
  obtain ⟨U,hU,hsU,hEstimate⟩ := exists_nhds_square hLinear
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hsU)
  refine ⟨ε,hε,?_⟩
  intro r hr u hu v hv hUV
  have hMem (x : ℝ) (hx : x ∈ Ioo (s-ε) (s+ε)) : (x,r) ∈ U := by
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    change |x-s| < ε ∧ |r-0| < ε
    refine ⟨abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    simpa only [sub_zero] using abs_lt.mpr hr
  have hB := hEstimate (mk_mem_prod (hMem v hv) (hMem u hu))
  have hVec : ((v,r) - (u,r) : ℝ × ℝ) = (v-u) • (1, 0) := by
    ext <;> simp
  have hNorm : ‖((v,r) - (u,r) : ℝ × ℝ)‖ = v-u := by
    rw [Prod.norm_def]
    change max |v-u| |r-r| = _
    rw [sub_self,abs_zero,abs_of_pos (sub_pos.mpr hUV),max_eq_left (sub_nonneg.mpr hUV.le)]
  change ‖f (v,r) - f (u,r) - D ((v,r) - (u,r))‖ ≤ D (1, 0) / 2 * ‖((v,r) - (u,r) : ℝ × ℝ)‖ at hB
  rw [hNorm,hVec,map_smul,smul_eq_mul,Real.norm_eq_abs] at hB
  have hPositive := mul_pos (half_pos hPos) (sub_pos.mpr hUV)
  have hLower := (abs_le.mp hB).1
  nlinarith

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {e : N.Edge} {a : DartAt N (dartStart N (e, false)) → ℝ}
variable {b : DartAt N (dartStart N (e, true)) → ℝ}
variable {C₀ : ActualVertexRailChart N R (dartStart N (e, false)) a}
variable {C₁ : ActualVertexRailChart N R (dartStart N (e, true)) b}

/-- Each actual rail's fixed-radius slice meets a transverse affine line
in its marked frame at most once locally; the radius can be chosen uniformly. -/
theorem ActualMarkedEdgeRails.transverse_affine_line_injective
    (G : ActualMarkedEdgeRails (R := R) e a b C₀ C₁) (side : Bool)
    (s : I) (h₀ : 0 < s.val) (h₁ : s.val < 1) (m : ℝ) :
    ∃ ε > 0, ∀ r ∈ Ioo (-ε) ε,
      StrictMonoOn (fun u =>
        (G.frame (G.strip side (u,r))).1 - m * (G.frame (G.strip side (u,r))).2)
        (Ioo (s.val-ε) (s.val+ε)) := by
  let f := fun q => G.frame (G.strip side q)
  obtain ⟨_,D,_,_,hD,_⟩ := G.interior_chart side s h₀ h₁
  have hFloor : ∀ᶠ u : ℝ in 𝓝 s.val, f (u,0) = (u,0) := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with u hu
    exact G.frame_strip_zero side ⟨u,hu.1.le,hu.2.le⟩
  have hLong := ribbon_rail_differential_longitudinal f s.val D hD hFloor
  let read : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - m • ContinuousLinearMap.snd ℝ ℝ ℝ
  apply strictMonoOn_horizontal_sections_of_hasStrictFDerivAt (read ∘ f) s.val (read.comp D)
  · exact read.hasStrictFDerivAt.comp (s.val,0) hD
  · change 0 < read (D (1, 0))
    rw [hLong]
    change (0 : ℝ) < 1 - m * 0
    simp

end WP.V5.Stage1.GeodesicNeighborhood
