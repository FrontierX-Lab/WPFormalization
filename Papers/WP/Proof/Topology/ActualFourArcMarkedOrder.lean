import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Coverage of the Jordan disk of two arcs by the two splicings with
a third arc. A missed interior point would give a logarithm on each
spliced disk. Their lifts agree along the common arc and hence would
give a continuous logarithm around the original boundary. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.Topology.ThreeArc

local notation "U" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- A closed side in its original Jordan coordinate. -/
def disk (E : ℂ ≃ₜ ℂ) : Set ℂ := E '' U

theorem mem_disk_iff (E : ℂ ≃ₜ ℂ) (z : ℂ) : z ∈ disk E ↔ E.symm z ∈ U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [E.symm_apply_apply]
  · exact fun h => ⟨E.symm z, h, E.apply_symm_apply z⟩

private theorem circle_has_no_log {u : ℂ} (hu : ‖u‖ < 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f S) (he : ∀ z ∈ S, Complex.exp (f z) = z - u) : False := by
  let w : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hn (t : ℝ) : ‖w t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hz (t : ℝ) : w t ≠ 0 := Complex.exp_ne_zero _
  have hs (t : ℝ) : w t ∈ S := mem_sphere_zero_iff_norm.mpr (hn t)
  have hc : Continuous (fun t => f (w t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp (hw.subtype_mk hs)
  let a : ℝ → ℂ := fun t => 1 + -u / w t
  have ha : Continuous a := continuous_const.add (continuous_const.div hw hz)
  have hsl (t : ℝ) : a t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, norm_neg, hn, div_one]
    exact hu
  let g : ℝ → ℂ := fun t => f (w t) - Complex.log (a t) - t * Complex.I
  have hg : Continuous g :=
    (hc.sub (ha.clog hsl)).sub (Complex.continuous_ofReal.mul continuous_const)
  have h1 (t : ℝ) : Complex.exp (g t) = 1 := by
    have h₁ : a t ≠ 0 := Complex.slitPlane_ne_zero (hsl t)
    change Complex.exp (f (w t) - Complex.log (a t) - t * Complex.I) = 1
    rw [Complex.exp_sub, Complex.exp_sub, he _ (hs t), Complex.exp_log h₁]
    change (w t - u) / a t / w t = 1
    rw [div_eq_iff (hz _), one_mul, div_eq_iff h₁]
    unfold a
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hz _), sub_eq_add_neg]
  have h := Complex.isCoveringMap_exp.const_of_comp hg
    (fun s t => Subtype.ext ((h1 s).trans (h1 t).symm)) (2 * Real.pi) 0
  have hw' : w (2 * Real.pi) = w 0 := by
    simp only [w, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
      Complex.exp_two_pi_mul_I, Complex.exp_zero]
  have hp : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne') Complex.I_ne_zero
  unfold g a at h
  rw [hw', Complex.ofReal_zero, zero_mul, sub_zero, sub_eq_self] at h
  exact hp h

private theorem chart_logarithm (E : ℂ ≃ₜ ℂ) (g : ℂ → ℂ) (hg : Continuous g)
    (h : ∀ x ∈ disk E, g x ≠ 0) (a : ℂ) (ha : a ∈ disk E) :
    ∃ f : ℂ → ℂ, ContinuousOn f (disk E) ∧ f a = Complex.log (g a) ∧
      ∀ x ∈ disk E, Complex.exp (f x) = g x := by
  classical
  let _ : ContractibleSpace U :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace U := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let G : C(U, ℂ) := ⟨fun z => g (E z), hg.comp (E.continuous.comp continuous_subtype_val)⟩
  let b : U := ⟨E.symm a, (mem_disk_iff E a).mp ha⟩
  have hb : Complex.exp (Complex.log (g a)) = G b := by
    change _ = g (E (E.symm a))
    rw [E.apply_symm_apply, Complex.exp_log (h _ ha)]
  obtain ⟨F, ⟨hF, hlift⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G hb
      (fun z => show g (E z) ≠ 0 from h _ ⟨z, z.property, rfl⟩)
  let f := fun x : ℂ => if hx : E.symm x ∈ U then F ⟨E.symm x, hx⟩ else 0
  have hfx (x : ℂ) (hx : x ∈ disk E) :
      f x = F ⟨E.symm x, (mem_disk_iff E x).mp hx⟩ := dite_eq_left _
  refine ⟨f, ?_, (hfx _ ha).trans hF, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let v : disk E → U := fun x => ⟨E.symm x, (mem_disk_iff E _).mp x.property⟩
    have hv : Continuous v := (E.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact (F.continuous.comp hv).congr (fun x => (hfx x x.property).symm)
  · intro x hx
    rw [hfx x hx]
    let b' : U := ⟨E.symm x, (mem_disk_iff E x).mp hx⟩
    exact (congrFun hlift b').trans (congrArg g (E.apply_symm_apply x))

/-- Splice with any connected third arc containing the common endpoints.
No polygonality, orientation or piecewise differentiability is needed. -/
theorem three_arc_inside_subset (A B C : Set ℂ) (E F G : ℂ ≃ₜ ℂ)
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsConnected C) (he : A ∩ B ⊆ C)
    (hE : E '' S = A ∪ B) (hF : A ∪ C ⊆ disk F) (hG : B ∪ C ⊆ disk G) :
    E '' ball (0 : ℂ) 1 ⊆ disk F ∪ disk G := by
  classical
  rintro z ⟨u, hu, rfl⟩
  by_contra hn
  let g : ℂ → ℂ := fun x => E.symm x - u
  have hg : Continuous g := E.symm.continuous.sub continuous_const
  have h (x : ℂ) (hx : x ∈ disk F ∪ disk G) : g x ≠ 0 :=
    sub_ne_zero.mpr fun e => hn (E.symm_apply_eq.mp e ▸ hx)
  have hCF : C ⊆ disk F := subset_union_right.trans hF
  have hCG : C ⊆ disk G := subset_union_right.trans hG
  obtain ⟨a, ha⟩ := hC.nonempty
  obtain ⟨f, hf, hfa, hfe⟩ :=
    chart_logarithm F g hg (fun x hx => h x (Or.inl hx)) a (hCF ha)
  obtain ⟨k, hk, hka, hke⟩ :=
    chart_logarithm G g hg (fun x hx => h x (Or.inr hx)) a (hCG ha)
  have heq : EqOn f k C := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn
    hC.isPreconnected (hf.mono hCF) (hk.mono hCG)
    (fun x hx => Subtype.ext ((hfe x (hCF hx)).trans (hke x (hCG hx)).symm))
    ha (hfa.trans hka.symm)
  let L : ℂ → ℂ := fun x => if x ∈ A then f x else k x
  have hL : EqOn L f A := fun _ hx => ite_eq_left hx
  have hK : EqOn L k B := by
    intro x hx
    by_cases h' : x ∈ A
    · exact (hL h').trans (heq (he ⟨h', hx⟩))
    · exact ite_eq_right h'
  have hcont : ContinuousOn L (A ∪ B) :=
    ((hf.mono (subset_union_left.trans hF)).congr hL).union_of_isClosed
      ((hk.mono (subset_union_left.trans hG)).congr hK) hA hB
  have hMap : MapsTo E S (A ∪ B) := mapsTo_iff_image_subset.mpr hE.subset
  apply circle_has_no_log (mem_ball_zero_iff.mp hu) (L ∘ E)
    (hcont.comp E.continuous.continuousOn hMap)
  intro v hv
  have hE' : g (E v) = v - u := congrArg (· - u) (E.symm_apply_apply v)
  rw [Function.comp_apply, ← hE']
  rcases hMap hv with hv' | hv'
  · rw [hL hv']
    exact hfe _ (hF (Or.inl hv'))
  · rw [hK hv']
    exact hke _ (hG (Or.inl hv'))

end WP.Topology.ThreeArc

end

/-! Inclusion and separation for closed sides of genuine Jordan charts. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.Topology.ThreeArc

local notation "U" => closedBall (0 : ℂ) 1

theorem compact_disk (E : ℂ ≃ₜ ℂ) : IsCompact (disk E) :=
  (isCompact_closedBall _ _).image E.continuous

theorem interior_disk (E : ℂ ≃ₜ ℂ) :
    interior (disk E) = E '' ball (0 : ℂ) 1 := by
  rw [disk, ← E.image_interior, interior_closedBall _ one_ne_zero]

theorem closure_interior_disk (E : ℂ ≃ₜ ℂ) : closure (interior (disk E)) = disk E := by
  rw [interior_disk, ← E.image_closure, closure_ball _ one_ne_zero, disk]

theorem connected_interior_disk (E : ℂ ≃ₜ ℂ) : IsPreconnected (interior (disk E)) := by
  rw [interior_disk]
  exact isPreconnected_ball.image E E.continuous.continuousOn

theorem connected_disk_exterior (E : ℂ ≃ₜ ℂ) : IsPreconnected (disk E)ᶜ := by
  let f : ℝ × ℂ → ℂ := fun x => x.1 • x.2
  have he : Uᶜ = f '' (Ioi (1 : ℝ) ×ˢ sphere (0 : ℂ) 1) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · intro h
      have hn : 0 < ‖z‖ := lt_trans one_pos h
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨h, ?_⟩, ?_⟩
      · change ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      · exact smul_inv_smul₀ hn.ne' z
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      have h : 1 < r := hr
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      change 1 < ‖r • w‖
      rw [norm_smul, hw', mul_one, Real.norm_of_nonneg (zero_le_one.trans h.le)]
      exact h
  rw [disk, ← E.image_compl, he]
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  exact ((isPreconnected_Ioi.prod (isPreconnected_sphere hr (0 : ℂ) 1)).image
    f hf.continuousOn).image E E.continuous.continuousOn

/-- A connected set avoiding the boundary stays on one side. -/
theorem connected_side {s t : Set ℂ} (hs : IsPreconnected s) (ht : IsClosed t)
    (h : ∀ x ∈ s, x ∉ frontier t) :
    s ⊆ interior t ∨ s ⊆ tᶜ := by
  apply isPreconnected_iff_subset_of_disjoint.mp hs _ _ isOpen_interior ht.isOpen_compl
  · intro x hx
    by_cases ht' : x ∈ t
    · exact Or.inl (Classical.byContradiction fun hi => h x hx ⟨subset_closure ht', hi⟩)
    · exact Or.inr ht'
  · exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2.2 (interior_subset hx.2.1)

/-- Filling an entire Jordan boundary inside a disk also fills its bounded side. -/
theorem disk_subset_of_frontier_subset (E F : ℂ ≃ₜ ℂ) (h : frontier (disk E) ⊆ disk F) :
    disk E ⊆ disk F := by
  have ha : ∀ x ∈ (disk F)ᶜ, x ∉ frontier (disk E) := fun _ hx hh => hx (h hh)
  rcases connected_side (connected_disk_exterior F) (compact_disk E).isClosed ha with he | he
  · exfalso
    apply ((compact_disk E).union (compact_disk F)).ne_univ
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ disk F
    · exact Or.inr hz
    · exact Or.inl (interior_subset (he hz))
  · exact fun _ hx => Classical.byContradiction fun hn => he hn hx

/-- If the two open sides meet, at least one boundary enters the other. -/
theorem frontier_enters_of_meet (E F : ℂ ≃ₜ ℂ)
    (h : (interior (disk E) ∩ interior (disk F)).Nonempty)
    (hne : disk E ≠ disk F) :
    (frontier (disk E) ∩ interior (disk F)).Nonempty ∨
      (frontier (disk F) ∩ interior (disk E)).Nonempty := by
  have sub (A B : ℂ ≃ₜ ℂ) (hm : (interior (disk A) ∩ interior (disk B)).Nonempty)
      (hh : ¬ (frontier (disk A) ∩ interior (disk B)).Nonempty) :
      disk B ⊆ disk A := by
    have ha : ∀ x ∈ interior (disk B), x ∉ frontier (disk A) :=
      fun x hx h' => hh ⟨x, h', hx⟩
    rcases connected_side (connected_interior_disk B) (compact_disk A).isClosed ha with h₁ | h₁
    · rw [← closure_interior_disk B, ← closure_interior_disk A]
      exact closure_mono h₁
    · obtain ⟨x, hx, hy⟩ := hm
      exact (h₁ hy (interior_subset hx)).elim
  by_contra hn
  have he := not_or.mp hn
  exact hne (Subset.antisymm (sub F E (by rw [inter_comm]; exact h) he.2) (sub E F h he.1))

end WP.Topology.ThreeArc

end

/-! The disk order of finitely many arcs with the same two endpoints.
The three-arc covering condition has a proof by winding for arbitrary
continuous Jordan parametrizations. No frontier is assumed polygonal. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.Topology.ThreeArc

/-- The chart of each pair is the filled side of its actual boundary.
The off-diagonal conditions leave the irrelevant diagonal unconstrained. -/
structure Cells (ι : Type*) where
  tips : Set ℂ
  arc : ι → Set ℂ
  chart : ι → ι → ℂ ≃ₜ ℂ
  nonempty (i : ι) : (arc i).Nonempty
  connected (i : ι) : IsPreconnected (arc i)
  off (i : ι) : ∀ x ∈ arc i, x ∉ tips
  disjoint {i j : ι} : i ≠ j → ∀ x ∈ arc i, x ∉ arc j
  boundary {i j : ι} : i ≠ j → frontier (disk (chart i j)) = tips ∪ arc i ∪ arc j
  cover {i j k : ι} : i ≠ j → i ≠ k → j ≠ k →
    interior (disk (chart i j)) ⊆ disk (chart i k) ∪ disk (chart j k)

namespace Cells

variable {ι : Type*} (C : Cells ι)

def region (i j : ι) : Set ℂ := disk (C.chart i j)

def between (i k j : ι) : Prop := C.arc k ⊆ interior (C.region i j)

theorem edge {i j : ι} (hij : i ≠ j) :
    frontier (C.region i j) = C.tips ∪ C.arc i ∪ C.arc j := C.boundary hij

theorem edge_mem {i j : ι} : frontier (C.region i j) ⊆ C.region i j :=
  (compact_disk _).isClosed.frontier_subset

theorem region_comm (i j : ι) : C.region i j = C.region j i := by
  by_cases h : i = j
  · rw [h]
  have he : frontier (C.region i j) = frontier (C.region j i) := by
    rw [C.edge h, C.edge (Ne.symm h)]
    exact union_right_comm _ _ _
  apply Subset.antisymm
  · apply disk_subset_of_frontier_subset
    change frontier (C.region i j) ⊆ C.region j i
    rw [he]
    exact C.edge_mem
  · apply disk_subset_of_frontier_subset
    change frontier (C.region j i) ⊆ C.region i j
    rw [← he]
    exact C.edge_mem

theorem between_symm {i j k : ι} (h : C.between i k j) : C.between j k i := by
  simpa only [between, C.region_comm j i] using h

theorem arc_in_region {i j : ι} (hij : i ≠ j) : C.arc i ⊆ C.region i j := by
  intro x hx
  apply C.edge_mem
  rw [C.edge hij]
  exact Or.inl (Or.inr hx)

theorem off_edge {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ℂ) (hx : x ∈ C.arc k) : x ∉ frontier (C.region i j) := by
  rw [C.edge hij]
  rintro ((h | h) | h)
  · exact C.off _ _ hx h
  · exact C.disjoint hik.symm _ hx h
  · exact C.disjoint hjk.symm _ hx h

theorem between_of_point {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ℂ} (hx : x ∈ C.arc k) (hy : x ∈ C.region i j) : C.between i k j := by
  rcases connected_side (C.connected k) (compact_disk (C.chart i j)).isClosed
    (C.off_edge hij hik hjk) with h | h
  · exact h
  · exact (h hx hy).elim

theorem split_left {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (h : C.between i k j) : C.region i k ⊆ C.region i j := by
  apply disk_subset_of_frontier_subset
  change frontier (C.region i k) ⊆ C.region i j
  rw [C.edge hik]
  rintro x (hx | hx)
  · apply C.edge_mem
    rw [C.edge hij]
    exact Or.inl hx
  · exact interior_subset (h hx)

theorem split_right {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (h : C.between i k j) : C.region j k ⊆ C.region i j := by
  rw [C.region_comm i j]
  exact C.split_left hij.symm hjk (C.between_symm h)

theorem between_incompatible {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (h : C.between i k j) : ¬ C.between i j k := by
  intro he
  obtain ⟨x, hx⟩ := C.nonempty j
  have ha : x ∈ frontier (C.region i j) := by
    rw [C.edge hij]
    exact Or.inr hx
  exact ha.2 (interior_mono (C.split_left hij hik h) (he hx))

private theorem enters {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ℂ} (hx : x ∈ frontier (C.region i k)) (hy : x ∈ interior (C.region i j)) :
    C.between i k j := by
  rw [C.edge hik] at hx
  rcases hx with h | h
  · have h' : x ∈ frontier (C.region i j) := by
      rw [C.edge hij]
      exact Or.inl h
    exact (h'.2 hy).elim
  · exact C.between_of_point hij hik hjk h (interior_subset hy)

theorem nested_of_meet {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ℂ} (hx : x ∈ interior (C.region i j)) (hy : x ∈ C.region i k) :
    C.between i k j ∨ C.between i j k := by
  by_cases h : x ∈ interior (C.region i k)
  · have hne : C.region i j ≠ C.region i k := by
      intro he
      obtain ⟨z, hz⟩ := C.nonempty k
      apply C.off_edge hij hik hjk _ hz
      rw [he, C.edge hik]
      exact Or.inr hz
    rcases frontier_enters_of_meet (C.chart i j) (C.chart i k) ⟨x, hx, h⟩ hne with
      ⟨z, hz, hw⟩ | ⟨z, hz, hw⟩
    · exact Or.inr (C.enters hik hij hjk.symm hz hw)
    · exact Or.inl (C.enters hij hik hjk hz hw)
  · exact Or.inl (C.enters hij hik hjk ⟨subset_closure hy, h⟩ hx)

/-- Exactly one of the three arcs lies inside the cycle of the other two. -/
theorem trichotomy {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C.between i k j ∨ C.between i j k ∨ C.between j i k := by
  let x := C.chart i j 0
  have hx : x ∈ interior (C.region i j) := by
    rw [region, interior_disk]
    exact ⟨0, by simp, rfl⟩
  rcases C.cover hij hik hjk hx with h | h
  · exact (C.nested_of_meet hij hik hjk hx h).imp_right Or.inl
  · rw [C.region_comm i j] at hx
    rcases C.nested_of_meet hij.symm hjk hik hx h with h₁ | h₁
    · exact Or.inl (C.between_symm h₁)
    · exact Or.inr (Or.inr h₁)

theorem split_disjoint {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : C.between i k j) :
    Disjoint (interior (C.region i k)) (interior (C.region j k)) := by
  rw [C.region_comm i k, C.region_comm j k]
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases C.nested_of_meet hik.symm hjk.symm hij hx (interior_subset hy) with h₁ | h₁
  · exact C.between_incompatible hij hik h (C.between_symm h₁)
  · exact C.between_incompatible hij.symm hjk (C.between_symm h) (C.between_symm h₁)

end Cells
end WP.Topology.ThreeArc

end

/-! Count the actual marked centres in each region. Between-ness is
visible from additivity, since every bigon contains a marked centre. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Topology.ThreeArc

structure Marked (ι : Type*) extends Cells ι where
  mark : Fin 3 → ℂ
  avoids {i j : ι} : i ≠ j → ∀ m, mark m ∉ frontier (toCells.region i j)
  occupied {i j : ι} : i ≠ j → ∃ m, mark m ∈ toCells.region i j

namespace Marked

variable {ι : Type*} (C : Marked ι)

open scoped Classical in
def labels (i j : ι) : Finset (Fin 3) :=
  Finset.univ.filter fun m => C.mark m ∈ C.region i j

def count (i j : ι) : ℕ := (C.labels i j).card

theorem mem_labels (i j : ι) (m : Fin 3) :
    m ∈ C.labels i j ↔ C.mark m ∈ C.region i j := by simp [labels]

theorem mem_labels_interior {i j : ι} (hij : i ≠ j) (m : Fin 3) :
    m ∈ C.labels i j ↔ C.mark m ∈ interior (C.region i j) := by
  rw [C.mem_labels]
  exact ⟨fun h => Classical.byContradiction fun hn => C.avoids hij m ⟨subset_closure h, hn⟩,
    fun h => interior_subset h⟩

theorem labels_comm (i j : ι) : C.labels i j = C.labels j i := by
  ext m
  rw [C.mem_labels, C.mem_labels, C.toCells.region_comm i j]

theorem count_comm (i j : ι) : C.count i j = C.count j i :=
  congrArg Finset.card (C.labels_comm i j)

theorem count_pos {i j : ι} (h : i ≠ j) : 0 < C.count i j := by
  obtain ⟨m, hm⟩ := C.occupied h
  exact Finset.card_pos.mpr ⟨m, (C.mem_labels i j m).mpr hm⟩

theorem count_le (i j : ι) : C.count i j ≤ 3 :=
  (C.labels i j).card_le_univ.trans_eq (Fintype.card_fin 3)

variable {i j k : ι}

theorem labels_split (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : C.between i k j) :
    C.labels i j = C.labels i k ∪ C.labels j k ∧
      Disjoint (C.labels i k) (C.labels j k) := by
  constructor
  · ext m
    rw [Finset.mem_union, C.mem_labels, C.mem_labels, C.mem_labels]
    constructor
    · intro hm
      exact C.cover hij hik hjk
        ((C.mem_labels_interior hij m).mp ((C.mem_labels i j m).mpr hm))
    · rintro (hm | hm)
      · exact C.toCells.split_left hij hik h hm
      · exact C.toCells.split_right hij hjk h hm
  · apply Finset.disjoint_left.mpr
    intro m hm hn
    exact Set.disjoint_left.mp (C.toCells.split_disjoint hij hik hjk h)
      ((C.mem_labels_interior hik m).mp hm) ((C.mem_labels_interior hjk m).mp hn)

theorem count_add (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : C.between i k j) : C.count i j = C.count i k + C.count j k := by
  have hs := C.labels_split hij hik hjk h
  exact (congrArg Finset.card hs.1).trans (Finset.card_union_of_disjoint hs.2)

theorem between_of_largest (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : C.count i k ≤ C.count i j) (hj : C.count j k ≤ C.count i j) :
    C.between i k j := by
  have h₁ := C.count_pos hik
  have h₂ := C.count_pos hjk
  rcases C.toCells.trichotomy hij hik hjk with h | h | h
  · exact h
  · have he := C.count_add hik hij hjk.symm h
    rw [C.count_comm k j] at he
    omega
  · have he := C.count_add hjk hij.symm hik.symm h
    rw [C.count_comm j i, C.count_comm k i] at he
    omega

theorem between_of_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : C.count i j = 3) : C.between i k j :=
  C.between_of_largest hij hik hjk ((C.count_le i k).trans h.ge) ((C.count_le j k).trans h.ge)

/-- Opposite pairs cannot both enclose the other two arcs. -/
theorem not_both_inside {l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hk : C.between i k j) (hl : C.between i l j) :
    ¬ C.between k i l := by
  have sub : C.region k l ⊆ C.region i j := by
    apply disk_subset_of_frontier_subset
    change frontier (C.region k l) ⊆ C.region i j
    rw [C.toCells.edge hkl]
    rintro x ((hx | hx) | hx)
    · apply C.toCells.edge_mem
      rw [C.toCells.edge hij]
      exact Or.inl (Or.inl hx)
    · exact interior_subset (hk hx)
    · exact interior_subset (hl hx)
  intro hi
  obtain ⟨x, hx⟩ := C.nonempty i
  have hx' : x ∈ frontier (C.region i j) := by
    rw [C.toCells.edge hij]
    exact Or.inl (Or.inr hx)
  exact hx'.2 (interior_mono sub (hi hx))

end Marked
end WP.Topology.ThreeArc

end

/-! In a twice-intersecting pair on a four-ended sphere, the two arcs of
each projected cuff alternate. The three bounded bigons carry the original
three finite marks one apiece, and the two bounded shores are different. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Topology.ThreeArc.Marked

variable {ι : Type*} (C : Marked ι) {a b c d : ι}

/-- A labelled configuration of two circles using four distinct arcs. -/
structure Pair (a b c d : ι) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  first : C.count a b = 2
  second : C.count c d = 2

/-- The linear order is a,c,b,d. The first curve has arcs a,b and
the second has c,d. Here a,d are on the unbounded face. -/
structure Alternating (a b c d : ι) : Prop extends C.Pair a b c d where
  outer : C.count a d = 3
  ac_one : C.count a c = 1
  cb_one : C.count c b = 1
  bd_one : C.count b d = 1
  left : C.between a c b
  right : C.between c b d
  outside_first : C.between a b d
  outside_second : C.between a c d

variable {C} (P : C.Pair a b c d)

include P

theorem Pair.swap_first : C.Pair b a c d :=
  ⟨P.ab.symm, P.bc, P.bd, P.ac, P.ad, P.cd, (C.count_comm b a).trans P.first, P.second⟩

theorem Pair.swap_second : C.Pair a b d c :=
  ⟨P.ab, P.ad, P.ac, P.bd, P.bc, P.cd.symm, P.first, (C.count_comm d c).trans P.second⟩

theorem Pair.outer_exists :
    C.count a d = 3 ∨ C.count a c = 3 ∨ C.count b d = 3 ∨ C.count b c = 3 := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨nad, nac, nbd, nbc⟩ := hn
  have had : C.count a d ≤ 2 := by
    have := C.count_le a d
    omega
  have hac : C.count a c ≤ 2 := by
    have := C.count_le a c
    omega
  have hbd : C.count b d ≤ 2 := by
    have := C.count_le b d
    omega
  have hbc : C.count b c ≤ 2 := by
    have := C.count_le b c
    omega
  have t₁ := C.between_of_largest P.ab P.ac P.bc (hac.trans P.first.ge) (hbc.trans P.first.ge)
  have t₂ := C.between_of_largest P.ab P.ad P.bd (had.trans P.first.ge) (hbd.trans P.first.ge)
  apply C.not_both_inside P.ab P.cd t₁ t₂
  apply C.between_of_largest P.cd P.ac.symm P.ad.symm
  · rw [C.count_comm c a, P.second]
    exact hac
  · rw [C.count_comm d a, P.second]
    exact had

theorem Pair.alternating_of_outer (h : C.count a d = 3) : C.Alternating a b c d := by
  have t₁ := C.between_of_three P.ad P.ab P.bd.symm h
  have t₂ := C.between_of_three P.ad P.ac P.cd.symm h
  have h₁ := C.count_add P.ad P.ab P.bd.symm t₁
  have h₂ := C.count_add P.ad P.ac P.cd.symm t₂
  rw [h, P.first, C.count_comm d b] at h₁
  rw [h, C.count_comm d c, P.second] at h₂
  have hac : C.count a c = 1 := by omega
  have hbd : C.count b d = 1 := by omega
  have hcb : C.count c b ≤ 2 := by
    by_contra! hgt
    have hle := C.count_le c b
    have t₃ := C.between_of_three P.bc.symm P.ac.symm P.ab.symm (by omega)
    exact C.not_both_inside P.ad P.bc.symm t₂ t₁ t₃
  have tl := C.between_of_largest P.ab P.ac P.bc
    (by rw [hac, P.first]; decide) (by rw [C.count_comm b c, P.first]; exact hcb)
  have tr := C.between_of_largest P.cd P.bc.symm P.bd.symm
    (hcb.trans P.second.ge) (by rw [C.count_comm d b, P.second, hbd]; decide)
  have he := C.count_add P.ab P.ac P.bc tl
  rw [P.first, hac, C.count_comm b c] at he
  exact ⟨P, h, hac, by omega, hbd, tl, tr, t₁, t₂⟩

theorem Pair.alternating :
    C.Alternating a b c d ∨ C.Alternating a b d c ∨
      C.Alternating b a c d ∨ C.Alternating b a d c := by
  rcases P.outer_exists with h | h | h | h
  · exact Or.inl (P.alternating_of_outer h)
  · exact Or.inr (Or.inl (P.swap_second.alternating_of_outer h))
  · exact Or.inr (Or.inr (Or.inl (P.swap_first.alternating_of_outer h)))
  · exact Or.inr (Or.inr (Or.inr (P.swap_first.swap_second.alternating_of_outer h)))

omit P in
theorem Alternating.distinct (h : C.Alternating a b c d) : C.labels a b ≠ C.labels c d := by
  have t := C.labels_split h.ad h.ac h.cd.symm h.outside_second
  have u := C.labels_split h.ab h.ac h.bc h.left
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (C.count_pos h.ac)
  intro he
  apply Finset.disjoint_left.mp t.2 hm
  rw [C.labels_comm d c, ← he, u.1]
  exact Finset.mem_union_left _ hm

/-- Two distinct original geodesic shores meeting in two points cannot
contain the same two finite marks. -/
theorem Pair.distinct : C.labels a b ≠ C.labels c d := by
  rcases P.alternating with h | h | h | h
  · exact h.distinct
  · rw [C.labels_comm c d]
    exact h.distinct
  · rw [C.labels_comm a b]
    exact h.distinct
  · rw [C.labels_comm a b, C.labels_comm c d]
    exact h.distinct

end WP.Topology.ThreeArc.Marked

end

/-! Build the full disk order from the literal closed arcs and the Jordan
charts of their pairwise unions. The covering lemma is applied here. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.Topology.ThreeArc

/-- The only data on the pairs of arcs are charts of their own frontiers.
In particular no order or nesting of the charts is supplied. -/
structure Diagram (ι : Type*) where
  tips : Set ℂ
  arc : ι → Set ℂ
  chart : ι → ι → ℂ ≃ₜ ℂ
  closed (i : ι) : IsClosed (arc i)
  connected (i : ι) : IsConnected (arc i)
  open_connected (i : ι) : IsConnected (arc i \ tips)
  tip_subset (i : ι) : tips ⊆ arc i
  meet {i j : ι} : i ≠ j → arc i ∩ arc j ⊆ tips
  param {i j : ι} : i ≠ j → chart i j '' sphere (0 : ℂ) 1 = arc i ∪ arc j

namespace Diagram

variable {ι : Type*} (D : Diagram ι)

theorem edge {i j : ι} (h : i ≠ j) : frontier (disk (D.chart i j)) = D.arc i ∪ D.arc j := by
  rw [disk, ← Homeomorph.image_frontier, frontier_closedBall _ one_ne_zero, D.param h]

theorem edge_subset {i j : ι} (h : i ≠ j) : D.arc i ∪ D.arc j ⊆ disk (D.chart i j) := by
  rw [← D.edge h]
  exact (compact_disk _).isClosed.frontier_subset

/-- The closed images of the true three-arc splicings give exactly the
covering condition for the separation and counting argument. -/
def cells : Cells ι where
  tips := D.tips
  arc i := D.arc i \ D.tips
  chart := D.chart
  nonempty i := (D.open_connected i).nonempty
  connected i := (D.open_connected i).isPreconnected
  off _ _ hx := hx.2
  disjoint h _ hx hy := hx.2 (D.meet h ⟨hx.1, hy.1⟩)
  boundary := by
    intro i j h
    rw [D.edge h]
    ext z
    by_cases hz : z ∈ D.tips
    · exact iff_of_true (Or.inl (D.tip_subset i hz)) (Or.inl (Or.inl hz))
    · simp only [mem_union, mem_sdiff, hz, not_false_eq_true, and_true, false_or]
  cover := by
    intro i j k hij hik hjk
    rw [interior_disk]
    exact three_arc_inside_subset (D.arc i) (D.arc j) (D.arc k) _ _ _
      (D.closed i) (D.closed j) (D.connected k) ((D.meet hij).trans (D.tip_subset k))
      (D.param hij) (D.edge_subset hik) (D.edge_subset hjk)

/-- Only non-emptiness of a bigon is needed from geodesic geometry. -/
def withMarks (m : Fin 3 → ℂ)
    (ha : ∀ i j, m j ∉ D.arc i)
    (hb : ∀ i j, i ≠ j → ∃ k, m k ∈ disk (D.chart i j)) :
    Marked ι where
  toCells := D.cells
  mark := m
  avoids := by
    intro i j h k
    change m k ∉ frontier (disk (D.chart i j))
    rw [D.edge h]
    exact fun h' => h'.elim (ha _ _) (ha _ _)
  occupied h := hb _ _ h

end Diagram
end WP.Topology.ThreeArc

end
