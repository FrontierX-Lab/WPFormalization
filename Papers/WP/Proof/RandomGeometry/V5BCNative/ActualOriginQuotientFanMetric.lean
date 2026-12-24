import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanHomeomorph
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization

/-! The actual side gluing recovers the hyperbolic distance as the minimum
of the sums of original distances in its finite triangle copies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "π" => OrbitSurface.projection S.lift.group

local instance : DiscreteTopology Γ := S.discrete
local instance : IsCancelSMul Γ ℍ := S.free

/-- The finite-chain lengths in the gluing of the original physical triangles.
Each link uses the actual upper-half-plane distance inside one physical triangle. -/
inductive ActualOriginFanChain (p : OrbitSurface Γ) : OrbitSurface Γ → ℝ → Prop
  | refl : ActualOriginFanChain p p 0
  | next {q : OrbitSurface Γ} {L : ℝ} (h : ActualOriginFanChain p q L)
      (t : ActualOriginQuotientFanCell S i) (x y : ℍ)
      (hx : klein x ∈ actualOriginLiftedFanTriangle S i (t,1))
      (hy : klein y ∈ actualOriginLiftedFanTriangle S i (t,1)) (hX : π x = q) :
      ActualOriginFanChain p (π y) (L + dist x y)

/-- No physical triangle chain is shorter than the actual quotient distance. -/
theorem actual_origin_fan_chain_dist_le {p q : OrbitSurface Γ} {L : ℝ}
    (h : ActualOriginFanChain S i p q L) : dist p q ≤ L := by
  induction h with
  | refl => simp
  | next _ _ x y _ _ hX ih =>
    exact (dist_triangle p (π x) (π y)).trans (add_le_add (hX.symm ▸ ih)
      (OrbitSurface.dist_projection_le Γ x y))

private theorem actual_origin_fan_chain_along_geodesic
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (γ : ℝ → ℍ) (hγ : Isometry γ) (a b : ℝ) (hab : a ≤ b) :
    ActualOriginFanChain S i (π (γ a)) (π (γ b)) (b-a) := by
  let V (t : ActualOriginLiftedFanCell S i) :=
    {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i t}
  have hV (t : ActualOriginLiftedFanCell S i) : IsClosed (V t) := by
    change IsClosed (klein ⁻¹' actualOriginLiftedFanTriangle S i t)
    apply IsClosed.preimage continuous_klein
    unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
    exact ((Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ).isClosed
  have hCover (x : ℍ) : ∃ t, x ∈ V t := by
    obtain ⟨t,ht⟩ := mem_iUnion.mp
      (actual_origin_lifted_fan_cover S i hf (by simpa using klein_norm_lt_one x))
    exact ⟨t,ht⟩
  have hNear (s : ℝ) : ∀ᶠ r in 𝓝 s, ∃ t, γ s ∈ V t ∧ γ r ∈ V t := by
    have hLoc := (actual_origin_lifted_fan_locally_finite_upstairs S i).eventually_subset hV (γ s)
    filter_upwards [hγ.continuous.continuousAt.eventually hLoc] with r hr
    obtain ⟨t,ht⟩ := hCover (γ r)
    exact ⟨t,hr ht,ht⟩
  let E := {r : ℝ | r ∈ Icc a b ∧ ActualOriginFanChain S i (π (γ a)) (π (γ r)) (r-a)}
  have ha : a ∈ E := by
    have h₀ : ActualOriginFanChain S i (π (γ a)) (π (γ a)) 0 := .refl
    exact ⟨⟨le_rfl,hab⟩,by simpa using h₀⟩
  have hB : BddAbove E := ⟨b,fun r hr => hr.1.2⟩
  let s := sSup E
  have hs : s ∈ Icc a b := ⟨le_csSup hB ha,csSup_le ⟨a,ha⟩ fun r hr => hr.1.2⟩
  have step (r u : ℝ) (hr : r ∈ E) (hu : u ∈ Icc a b) (hru : r ≤ u)
      (t : ActualOriginLiftedFanCell S i) (hrt : γ r ∈ V t) (hut : γ u ∈ V t) : u ∈ E := by
    rcases t with ⟨t,g⟩
    rw [show V (t,g) = (g • {z : ℍ | klein z ∈ convexHull ℝ
      (range (actualOriginQuotientFanVertex S i t))}) from
      actual_origin_lifted_fan_closed_eq_smul S i (t,g)] at hrt hut
    obtain ⟨x,hx,hxG⟩ := hrt
    obtain ⟨y,hy,hyG⟩ := hut
    change g • x = γ r at hxG
    change g • y = γ u at hyG
    have hxP : π x = π (γ r) := by rw [←hxG,OrbitSurface.projection_smul]
    have hyP : π y = π (γ u) := by rw [←hyG,OrbitSurface.projection_smul]
    have hX : klein x ∈ actualOriginLiftedFanTriangle S i (t,1) := by
      simp only [actualOriginLiftedFanTriangle,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul]
      rwa [actual_origin_quotient_fan_triangle_eq_hull S i t]
    have hY : klein y ∈ actualOriginLiftedFanTriangle S i (t,1) := by
      simp only [actualOriginLiftedFanTriangle,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul]
      rwa [actual_origin_quotient_fan_triangle_eq_hull S i t]
    have hCost : dist x y = u-r := by
      rw [←(OrbitSurface.isometry_action Γ g).dist_eq x y,hxG,hyG,hγ.dist_eq,Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hru),neg_sub]
    have hChain := ActualOriginFanChain.next hr.2 t x y hX hY hxP
    rw [hyP,hCost,show r-a+(u-r) = u-a by ring] at hChain
    exact ⟨hu,hChain⟩
  have hsE : s ∈ E := by
    obtain ⟨r,⟨t,hst,hrt⟩,hr⟩ := mem_closure_iff_nhds.mp (csSup_mem_closure ⟨a,ha⟩ hB) _ (hNear s)
    exact step r s hr hs (le_csSup hB hr) t hrt hst
  have hsEq : s = b := by
    apply eq_of_le_of_not_lt hs.2
    intro hl
    obtain ⟨ε,hε,hSmall⟩ := Metric.mem_nhds_iff.mp (hNear s)
    obtain ⟨r,hsr,hr⟩ := exists_between (lt_min (lt_add_of_pos_right s hε) hl)
    have hrB : r ∈ ball s ε := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hsr)]
      exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hr.trans_le (min_le_left _ _))
    obtain ⟨t,hst,hrt⟩ := hSmall hrB
    have hrE := step s r hsE ⟨hs.1.trans hsr.le,hr.le.trans (min_le_right _ _)⟩ hsr.le t hst hrt
    exact hsr.not_ge (le_csSup hB hrE)
  exact (hsEq ▸ hsE : b ∈ E).2

private theorem actual_origin_exists_oriented_geodesic (x y : ℍ) :
    ∃ (γ : ℝ → ℍ) (a b : ℝ), Isometry γ ∧ a ≤ b ∧ γ a = x ∧ γ b = y := by
  obtain ⟨Q,hX,hY⟩ := canonical_exists_pair_vertical x y
  let l := Real.log (Q • x).im
  let r := Real.log (Q • y).im
  let s : ℝ := if l ≤ r then 1 else -1
  let f (t : ℝ) : ℍ := ⟨⟨0,Real.exp (s*t)⟩,Real.exp_pos _⟩
  let γ (t : ℝ) := Q⁻¹ • f t
  have hS : s*s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hAbs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  refine ⟨γ,s*l,s*r,Isometry.of_dist_eq (fun a b => ?_),?_,?_,?_⟩
  · change dist (Q⁻¹ • f a) (Q⁻¹ • f b) = dist a b
    rw [(isometry_smul ℍ Q⁻¹).dist_eq,UpperHalfPlane.dist_of_re_eq (z := f a) (w := f b) rfl]
    change dist (Real.log (Real.exp (s*a))) (Real.log (Real.exp (s*b))) = dist a b
    rw [Real.log_exp,Real.log_exp,Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,hAbs,one_mul]
  · dsimp only [s]
    split_ifs with h
    · simpa using h
    · simpa using (le_of_not_ge h)
  · have hF : f (s*l) = Q • x := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hX.symm
      · change Real.exp (s*(s*l)) = (Q • x).im
        rw [←mul_assoc,hS,one_mul,Real.exp_log (Q • x).im_pos]
    rw [show γ (s*l) = Q⁻¹ • f (s*l) from rfl,hF,inv_smul_smul]
  · have hF : f (s*r) = Q • y := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hY.symm
      · change Real.exp (s*(s*r)) = (Q • y).im
        rw [←mul_assoc,hS,one_mul,Real.exp_log (Q • y).im_pos]
    rw [show γ (s*r) = Q⁻¹ • f (s*r) from rfl,hF,inv_smul_smul]

/-- The exact quotient distance is achieved by a finite chain of original
physical triangle links, as in the glued path metric. -/
theorem actual_origin_fan_chain_attains_dist
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) (p q : OrbitSurface Γ) :
    ActualOriginFanChain S i p q (dist p q) := by
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq Γ x y
  obtain ⟨γ,a,b,hγ,hab,hX,hY⟩ := actual_origin_exists_oriented_geodesic x (g • y)
  have hChain := actual_origin_fan_chain_along_geodesic S i hf γ hγ a b hab
  have hLen : b-a = dist x (g • y) := by
    rw [←hX,←hY,hγ.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  rw [hX,hY,OrbitSurface.projection_smul,hLen] at hChain
  exact hg.symm ▸ hChain

/-- The physical chain path metric of the exact finite side gluing is the
original hyperbolic metric, as an attained minimum. -/
theorem actual_origin_fan_chain_lengths_isLeast
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) (p q : OrbitSurface Γ) :
    IsLeast {L : ℝ | ActualOriginFanChain S i p q L} (dist p q) :=
  ⟨actual_origin_fan_chain_attains_dist S i hf p q,
    fun _ h => actual_origin_fan_chain_dist_le S i h⟩

end WP.V5.Brownian.BC
