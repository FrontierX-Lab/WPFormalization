import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeAtlasArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActual

/-! Compact cutoffs whose whole supports lie in a single frame of native cohomology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale ComplexEtale.Pieces

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R" => Joint.comparisons st
local notation "Idx" => Index (families st)

/-- One fixed native frame for all parameters in a compact support and their germs. -/
structure Window (i : Idx) (K : Set (Model d)) where
  x : (families st i.1).base
  param : Model d → Point (Spec (Chart.patch i.1 x).ring)
  regular : ∀ z ∈ K, AnalyticPoints param z
  projects : ∀ z ∈ K, ∀ᶠ t in 𝓝 z, param t ≫ (Chart.patch i.1 x).inc = base i t

structure FramedCutoff where
  piece : Cutoff (P)
  window : Window piece.target piece.support

theorem small_cutoff (i : Idx) (z : Model d) (hz : z ∈ (P i).coordinates.domain) :
    ∃ c : FramedCutoff, c.piece.target = i ∧ c.piece.weight z = 1 := by
  let x := Patch.atBase i.1 (base i) z
  obtain ⟨f,hf,he⟩ := Patch.lift_to_frame i.1 (regular i hz)
  let W := {v | v ∈ (P i).coordinates.domain ∧ AnalyticPoints f v ∧
    ∀ᶠ t in 𝓝 v, f t ≫ (Chart.patch i.1 x).inc = base i t}
  have hw : W ∈ 𝓝 z := by
    have hr : ∀ᶠ v in 𝓝 z, AnalyticPoints f v := eventually_eventually_nhds.mpr hf
    filter_upwards [(P i).coordinates.isOpen.mem_nhds hz,hr,eventually_eventually_nhds.mpr he]
      with v hv hv' hv''
    exact ⟨hv,hv',hv''⟩
  obtain ⟨c,hc,hs,h₁⟩ := cutoff_at (P) i z hw (fun _ h => h.1)
  have h : Nonempty (Window c.target c.support) := by
    rw [hc]
    exact ⟨⟨x,f,fun _ h => (hs h).2.1,fun _ h => (hs h).2.2⟩⟩
  exact ⟨⟨c,h.some⟩,hc,h₁⟩

private theorem covers (b : (P).Orbits) : ∃ c : FramedCutoff, b ∈ c.piece.saturation := by
  obtain ⟨⟨i,x⟩,rfl⟩ := (P).orbit_surjective b
  obtain ⟨c,h,h₁⟩ := small_cutoff i x.val x.property
  have hp : 0 < c.piece.weight x.val := h₁.symm ▸ one_pos
  refine ⟨c,(c.piece.mem_saturation _).mpr
    (c.piece.active_iff.mpr ⟨x.val,c.piece.supported _ hp.ne',hp,?_⟩)⟩
  rw [h]
  exact ⟨𝟙 _⟩

/-- Finite, with the original orbit relation including isotropy. -/
structure FramedCover where
  n : ℕ
  cover : (P).FiniteCover n
  window : ∀ k, Window (cover.piece k).target (cover.piece k).support

private theorem finite_refinement {ι T : Type} {g n m : ℕ} {Y : ι → Family g n}
    (Q : Pieces Y m) (S : Q.Pairs) [CompactSpace Q.Orbits] (c : T → Cutoff Q)
    (h : ∀ b : Q.Orbits, ∃ t, b ∈ (c t).saturation) :
    ∃ (l : ℕ) (f : Fin l → T), ∀ i z, z ∈ (Q i).coordinates.domain →
      ∃ k, (c (f k)).active i z := by
  classical
  have hc : Set.univ ⊆ ⋃ t, (c t).saturation := fun b _ => Set.mem_iUnion.mpr (h b)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun t =>
    (c t).open_saturation S) hc
  let e := Fintype.equivFin ↥s
  refine ⟨_,fun k => (e.symm k).val,?_⟩
  intro i z hz
  obtain ⟨t,ha,hb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (Q.orbit ⟨i,z,hz⟩)))
  refine ⟨e ⟨t,ha⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact ((c t).mem_saturation _).mp hb

theorem exists_cover : Nonempty FramedCover := by
  let _ := Joint.actual_compact st
  obtain ⟨n,f,hf⟩ := finite_refinement (P) (R) FramedCutoff.piece covers
  exact ⟨⟨n,⟨fun k => (f k).piece,hf⟩,fun k => (f k).window⟩⟩

def framedCover : FramedCover := exists_cover.some

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
