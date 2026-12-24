import Papers.WP.Proof.Critical.PantsClusterJordan
import Papers.WP.Proof.Topology.Classical.PlanarInvarianceOfDomain
import Papers.WP.Proof.Topology.PlanarJordan

/-! An open Möbius strip cannot be embedded in the plane. Its central
circle has two Jordan sides, while its complement in the strip is connected. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.PantsCluster

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

private theorem mobius_planar_range_open (f : C(ℝ × ℝ, ℂ))
    (hfiber : ∀ p q, f p = f q →
      ∃ k : ℤ, p.1 = q.1 + k ∧ p.2 = (-1 : ℝ) ^ k * q.2) :
    IsOpen (range f) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, rfl⟩
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (x.1 - 1 / 3) (x.1 + 1 / 3)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_fst
  let g : U → ℝ × ℝ := fun p => e (f p)
  have hg : Continuous g := e.continuous.comp (f.continuous.comp continuous_subtype_val)
  have hgi : Function.Injective g := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
    obtain ⟨k, hk₁, hk₂⟩ := hfiber p q (e.injective heq)
    change x.1 - 1 / 3 < p.1 ∧ p.1 < x.1 + 1 / 3 at hp
    change x.1 - 1 / 3 < q.1 ∧ q.1 < x.1 + 1 / 3 at hq
    have hLo : (-1 : ℝ) < (k : ℝ) := by linarith [hp.1, hq.2]
    have hHi : (k : ℝ) < 1 := by linarith [hp.2, hq.1]
    have hLoI : (-1 : ℤ) < k := by exact_mod_cast hLo
    have hHiI : k < (1 : ℤ) := by exact_mod_cast hHi
    have hk : k = 0 := by omega
    apply Subtype.ext
    exact Prod.ext (by simpa [hk] using hk₁) (by simpa [hk] using hk₂)
  have hG := WP.Topology.Classical.PlanarInvarianceOfDomain.planar_invariance_of_domain
    U hU g hg hgi
  have hxU : x ∈ U := by
    change x.1 - 1 / 3 < x.1 ∧ x.1 < x.1 + 1 / 3
    constructor <;> linarith
  refine Filter.mem_of_superset ((hG.preimage e.continuous).mem_nhds
    (show e (f x) ∈ range g from ⟨⟨x, hxU⟩, rfl⟩)) ?_
  rintro y ⟨p, hp⟩
  exact ⟨p.val, e.injective hp⟩

/-- The actual central circle of an embedded open Möbius strip would
separate its image into two nonempty relatively open pieces. The twist
identifies both pieces with one connected half of the covering strip. -/
theorem not_exists_planar_mobius_strip : ¬ ∃ f : C(ℝ × ℝ, ℂ),
    (∀ x y, f (x + 1, -y) = f (x, y)) ∧
    (∀ p q, f p = f q → ∃ k : ℤ, p.1 = q.1 + k ∧ p.2 = (-1 : ℝ) ^ k * q.2) := by
  rintro ⟨f, hdeck, hfiber⟩
  let c : ClosedLoop ℂ :=
    { map := ⟨fun t => f (t.val, 0), f.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)⟩
      closed := by simpa using (hdeck 0 0).symm }
  have hc : c.Simple := by
    intro s hs t ht heq
    obtain ⟨k, hk, _⟩ := hfiber (s.val, 0) (t.val, 0) heq
    have hs₀ : 0 ≤ s.val := s.property.1
    have ht₀ : 0 ≤ t.val := t.property.1
    have hs₁ : s.val < 1 := hs.2
    have ht₁ : t.val < 1 := ht.2
    have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
    have hhi : (k : ℝ) < 1 := by linarith
    have hloI : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hhiI : k < (1 : ℤ) := by exact_mod_cast hhi
    have hzero : k = 0 := by omega
    exact Subtype.ext (by simpa [hzero] using hk)
  let e₀ := loopCircleHomeomorphSphere
  let g : C(sphere (0 : ℂ) 1, ℂ) := c.circleMap.comp ⟨e₀.symm, e₀.symm.continuous⟩
  have hg : Function.Injective g := (simple_loop_circleMap_injective c hc).comp e₀.symm.injective
  obtain ⟨e, he⟩ := WP.Topology.PlanarJordan.extend_circle g hg
  let L := range (fun x : ℝ => f (x, 0))
  have hperiod : Function.Periodic (fun x : ℝ => f (x, 0)) 1 := fun x => by
    simpa using hdeck x 0
  have hLG : range g = L := by
    have hEq : range g = c.trace := by
      rw [← loop_circleMap_range_eq_trace]
      exact (Function.Surjective.range_comp e₀.symm.surjective c.circleMap)
    rw [hEq]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨Int.fract x, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      change f (Int.fract x, 0) = f (x, 0)
      simpa only [Int.fract, mul_one] using hperiod.sub_int_mul_eq (x := x) ⌊x⌋
  have hLS : e '' sphere (0 : ℂ) 1 = L := by
    rw [← hLG]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, (he ⟨w, hw⟩).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.property, he w⟩
  let V := {p : ℝ × ℝ | 0 < p.2}
  have hV : IsPreconnected V :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  have hSides : f '' V = range f \ L := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨k, _, hk⟩ := hfiber p (x, 0) hx.symm
      have hp₀ : p.2 = 0 := by simpa using hk
      exact (ne_of_gt hp) hp₀
    · rintro ⟨⟨p, rfl⟩, hp⟩
      rcases lt_trichotomy p.2 0 with hlt | heq | hgt
      · exact ⟨(p.1 + 1, -p.2), neg_pos.mpr hlt, hdeck p.1 p.2⟩
      · exact False.elim (hp ⟨p.1, by rw [← heq]⟩)
      · exact ⟨p, hgt, rfl⟩
  let U := e ⁻¹' range f
  have hU : IsOpen U := (mobius_planar_range_open f hfiber).preimage e.continuous
  have hz : (1 : ℂ) ∈ sphere 0 1 := by simp
  have hzU : (1 : ℂ) ∈ U := by
    have heL : e 1 ∈ L := hLS ▸ mem_image_of_mem e hz
    obtain ⟨t, ht⟩ := heL
    exact ⟨(t, 0), ht⟩
  have hn₁ : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact sphere_subset_closedBall hz
  have hn₂ : (1 : ℂ) ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact fun h => (mem_ball_zero_iff.mp h).ne (mem_sphere_zero_iff_norm.mp hz)
  obtain ⟨a, haU, ha⟩ := mem_closure_iff.mp hn₁ U hU hzU
  obtain ⟨b, hbU, hb⟩ := mem_closure_iff.mp hn₂ U hU hzU
  have haNorm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hbNorm : 1 < ‖b‖ := lt_of_not_ge (fun h => hb (mem_closedBall_zero_iff.mpr h))
  have hImage (z : ℂ) (hzU : z ∈ U) (hn : ‖z‖ ≠ 1) : e z ∈ f '' V := by
    rw [hSides]
    refine ⟨hzU, ?_⟩
    rw [← hLS]
    rintro ⟨w, hw, hwz⟩
    exact hn (e.injective hwz ▸ mem_sphere_zero_iff_norm.mp hw)
  let F : ℂ → ℝ := fun z => ‖e.symm z‖
  have hF : Continuous F := continuous_norm.comp e.symm.continuous
  have hConn : IsPreconnected (F '' (f '' V)) :=
    (hV.image f f.continuous.continuousOn).image F hF.continuousOn
  have haF : ‖a‖ ∈ F '' (f '' V) :=
    ⟨e a, hImage a haU (ne_of_lt haNorm), by simp [F]⟩
  have hbF : ‖b‖ ∈ F '' (f '' V) :=
    ⟨e b, hImage b hbU (ne_of_gt hbNorm), by simp [F]⟩
  obtain ⟨p, hp, hNorm⟩ := hConn.ordConnected.out haF hbF
    (show (1 : ℝ) ∈ Icc ‖a‖ ‖b‖ from ⟨haNorm.le, hbNorm.le⟩)
  rw [hSides] at hp
  apply hp.2
  rw [← hLS]
  exact ⟨e.symm p, mem_sphere_zero_iff_norm.mpr hNorm, e.apply_symm_apply p⟩

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
