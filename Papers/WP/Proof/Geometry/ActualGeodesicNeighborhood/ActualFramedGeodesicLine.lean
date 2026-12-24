import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TransverseRailCrossing
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing

/-! The single-crossing estimate for an actual rail holds for a distinct
lifted geodesic through an interior point of that original rail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- The written Klein frame preserves affine lines, with origin translated
by the original physical starting point. -/
theorem kleinOrientedEdgeFrame_affine_combination (A B : ℂ) (hAB : A ≠ B)
    (x y : ℂ) (t : ℝ) :
    kleinOrientedEdgeFrame A B hAB (x + t • (y-x)) =
      kleinOrientedEdgeFrame A B hAB x +
        t • (kleinOrientedEdgeFrame A B hAB y - kleinOrientedEdgeFrame A B hAB x) := by
  let u := B-A
  let v := -(u*Complex.I)
  let d := cross u v
  apply Prod.ext
  · change cross (x + t • (y-x) - A) v / d =
      cross (x-A) v / d + t * (cross (y-A) v / d - cross (x-A) v / d)
    simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  · change cross u (x + t • (y-x) - A) / d =
      cross u (x-A) / d + t * (cross u (y-A) / d - cross u (x-A) / d)
    simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

private theorem klein_affine_segment_coefficient (b : ℝ → ℍ) (hb : Isometry b)
    (s t u : ℝ) (hs : s < u) (ht : u < t) :
    ∃ q ∈ Ioo (0 : ℝ) 1, klein (b u) = klein (b s) + q • (klein (b t) - klein (b s)) := by
  have hMem : klein (b u) ∈ segment ℝ (klein (b s)) (klein (b t)) := by
    rw [←klein_image_isometric_interval b hb s t]
    exact ⟨b u,mem_image_of_mem b (Icc_subset_uIcc ⟨hs.le,ht.le⟩),rfl⟩
  obtain ⟨a,q,ha,hq,haq,hEq⟩ := hMem
  have he : klein (b u) = klein (b s) + q • (klein (b t) - klein (b s)) := by
    rw [←hEq,show a = 1-q by linarith,sub_smul,one_smul,smul_sub]
    abel
  refine ⟨q,⟨lt_of_le_of_ne hq ?_,lt_of_le_of_ne (by linarith) ?_⟩,he⟩
  · intro h
    have h' : klein (b u) = klein (b s) := by rw [he,←h,zero_smul,add_zero]
    exact hs.ne ((hb.injective (klein_injective h')).symm)
  · intro h
    have h' : klein (b u) = klein (b t) := by rw [he,h,one_smul]; abel
    exact ht.ne (hb.injective (klein_injective h'))

private theorem affine_scalar_constant_on_complete_geodesic
    (b : ℝ → ℍ) (hb : Isometry b) (f : ℂ → ℝ)
    (hf : ∀ x y : ℂ, ∀ t : ℝ, f (x + t • (y-x)) = f x + t * (f y-f x))
    (s t : ℝ) (hst : s < t) (hEq : f (klein (b s)) = f (klein (b t))) :
    ∀ u, f (klein (b u)) = f (klein (b s)) := by
  intro u
  rcases lt_trichotomy u s with hLeft | rfl | hRight
  · obtain ⟨q,hq,he⟩ := klein_affine_segment_coefficient b hb u t s hLeft hst
    have he' := congrArg f he
    rw [hf,←hEq] at he'
    have h := mul_eq_zero.mp (show (1-q)*(f (klein (b u))-f (klein (b s))) = 0 by
      nlinarith only [he'])
    exact sub_eq_zero.mp (h.resolve_left (sub_pos.mpr hq.2).ne')
  · rfl
  · rcases lt_trichotomy u t with hMid | rfl | hFar
    · obtain ⟨q,_,he⟩ := klein_affine_segment_coefficient b hb s t u hRight hMid
      rw [he,hf,←hEq,sub_self,mul_zero,add_zero]
    · exact hEq.symm
    · obtain ⟨q,hq,he⟩ := klein_affine_segment_coefficient b hb s u t hst hFar
      have h : q*(f (klein (b u))-f (klein (b s))) = 0 := by
        have he' := congrArg f he
        rw [hf,←hEq] at he'
        linarith only [he']
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq.1.ne')

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {e : N.Edge} {a : DartAt N (dartStart N (e, false)) → ℝ}
variable {b : DartAt N (dartStart N (e, true)) → ℝ}
variable {C₀ : ActualVertexRailChart N R (dartStart N (e, false)) a}
variable {C₁ : ActualVertexRailChart N R (dartStart N (e, true)) b}

/-- Two distinct original lifts crossing in an interior point of a marked
edge have at most one intersection on each sufficiently narrow rail slice. -/
theorem ActualMarkedEdgeRails.transverse_lifted_geodesic_slice
    (G : ActualMarkedEdgeRails (R := R) e a b C₀ C₁) (side : Bool)
    (A B : ℂ) (hAB : A ≠ B) (hFrame : G.frame = kleinOrientedEdgeFrame A B hAB)
    (s : I) (h₀ : 0 < s.val) (h₁ : s.val < 1)
    (γ : ℝ → ℍ) (hγ : Isometry γ) (t : ℝ)
    (hAt : G.frame (klein (γ t)) = (s.val, 0))
    (hDistinct : range (C₀.lift G.initial) ≠ range γ) :
    ∃ ε > 0, ∀ r ∈ Ioo (-ε) ε,
      ((fun u => G.strip side (u,r)) '' Ioo (s.val-ε) (s.val+ε) ∩
        klein '' range γ).Subsingleton := by
  let Q := G.frame ∘ klein ∘ γ
  have hAtQ : Q t = (s.val, 0) := hAt
  have hNonhorizontal : ∃ v : ℝ, (Q v).2 ≠ 0 := by
    by_contra! hh
    have hCont : Continuous (fun u => (Q u).1) :=
      continuous_fst.comp (G.frame.continuous.comp (continuous_klein.comp hγ.continuous))
    have ht : (Q t).1 ∈ Ioo (0 : ℝ) 1 := by
      rw [hAtQ]
      exact ⟨h₀,h₁⟩
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
      (hCont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2))
    let v := t+ε/2
    have hv : v ∈ ball t ε := by
      rw [mem_ball,Real.dist_eq]
      dsimp [v]
      rw [add_sub_cancel_left]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have hRead (u : ℝ) (hu : (Q u).1 ∈ Ioo (0 : ℝ) 1) : γ u ∈ range (C₀.lift G.initial) := by
      let x : I := ⟨(Q u).1,hu.1.le,hu.2.le⟩
      let p := G.parameter.symm x
      refine ⟨p.val,klein_injective (G.frame.injective ?_)⟩
      rw [G.frame_floor p, G.parameter.apply_symm_apply x]
      exact Prod.ext rfl (hh u).symm
    apply hDistinct
    exact line_range_eq_of_two_points (C₀.lift G.initial) γ (C₀.lift_isometry G.initial) hγ
      (fun he => (show t ≠ v by dsimp [v]; linarith) (hγ.injective he))
      (hRead t ht) (hRead v (hBall hv)) (mem_range_self t) (mem_range_self v)
  obtain ⟨v,hv⟩ := hNonhorizontal
  let m := ((Q v).1-s.val)/(Q v).2
  let f (z : ℂ) := (G.frame z).1 - m*(G.frame z).2
  have hf (x y : ℂ) (r : ℝ) : f (x+r • (y-x)) = f x+r*(f y-f x) := by
    dsimp only [f]
    rw [hFrame,kleinOrientedEdgeFrame_affine_combination]
    change _ + r*(_-_) - m*(_ + r*(_-_)) = _
    ring
  have hfT : f (klein (γ t)) = s.val := by
    dsimp only [f]
    rw [hAt]
    ring
  have hfV : f (klein (γ v)) = s.val := by
    change (Q v).1 - ((Q v).1-s.val)/(Q v).2*(Q v).2 = s.val
    rw [div_mul_cancel₀ _ hv]
    ring
  have hTv : t ≠ v := fun h => hv (by rw [←h,hAtQ])
  have hF (u : ℝ) : f (klein (γ u)) = s.val := by
    rcases lt_or_gt_of_ne hTv with h | h
    · exact (affine_scalar_constant_on_complete_geodesic γ hγ f hf t v h
        (hfT.trans hfV.symm) u).trans hfT
    · exact (affine_scalar_constant_on_complete_geodesic γ hγ f hf v t h
        (hfV.trans hfT.symm) u).trans hfV
  obtain ⟨ε,hε,hMono⟩ := G.transverse_affine_line_injective side s h₀ h₁ m
  refine ⟨ε,hε,?_⟩
  intro r hr x hx y hy
  obtain ⟨u,hu,huX⟩ := hx.1
  obtain ⟨v,hv,hvY⟩ := hy.1
  have hValue (z : ℂ) (hz : z ∈ klein '' range γ) : f z = s.val := by
    obtain ⟨_,⟨w,rfl⟩,rfl⟩ := hz
    exact hF w
  have hu' := (congrArg f huX).trans (hValue x hx.2)
  have hv' := (congrArg f hvY).trans (hValue y hy.2)
  have he := (hMono r hr).injOn hu hv (hu'.trans hv'.symm)
  exact huX.symm.trans (he ▸ hvY)

end WP.V5.Stage1.GeodesicNeighborhood
