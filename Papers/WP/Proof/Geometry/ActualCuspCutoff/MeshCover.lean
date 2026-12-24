import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshFaces
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshDual
/-! Every surface point lies in the normal convex hull of a mesh face. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

def chart (N : Net F V) (x : X) (i : V) : ℂ := F.log x (N.site i)

theorem plane_limit (N : Net F V) (hw : Good w) (x : X) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    ∃ i, N.plane w x v i + ‖v‖ ^ 2 ≤ 1 + 900 * ε := by
  obtain ⟨z, rfl⟩ := F.onto x v (by linarith)
  change F.d x z ≤ 2 at hv
  obtain ⟨i, hi⟩ := N.cover z
  have hx : F.d x (N.site i) ≤ 30 := by linarith [F.tri x z (N.site i)]
  have h := (abs_le.mp (N.plane_bound w (by linarith : F.d x z ≤ 30) hx)).1
  have hf : N.power w z i ≤ 1 := by
    unfold power
    nlinarith [F.nn z (N.site i), (hw i).1]
  refine ⟨i, ?_⟩
  change N.plane w x (F.log x z) i + F.d x z ^ 2 ≤ _
  linarith

theorem find_peak [Finite V] (N : Net F V) (hw : Good w) (x : X) :
    ∃ v c, Peak (N.power w x) (N.chart x) v c := by
  apply Peak.exists_peak
  · intro i
    unfold power
    nlinarith [(hw i).2]
  · intro v hv
    obtain ⟨i, hi⟩ := N.plane_limit hw x hv.le
    rw [hv] at hi
    exact ⟨i, show N.plane w x v i < -1 by linarith [F.small]⟩

theorem face_at_peak [Finite V] (hw : Good w) (hs : N.protectedSites w) {v : ℂ} {c : ℝ}
    (h : Peak (N.power w x) (N.chart x) v c) :
    ∃ T : N.Face w, F.d x T.center ≤ 6 ∧
      ∀ i, Peak.active (N.power w x) (N.chart x) v c i ↔ i ∈ T.set := by
  classical
  obtain ⟨z, rfl⟩ := F.onto x v (h.inside.le.trans (by norm_num))
  let v := F.log x z
  let active := Peak.active (N.power w x) (N.chart x) v c
  have hz : F.d x z ≤ 2 := h.inside.le
  have hn (a : V) (ha : active a) : N.near w z (2000 * ε) a := by
    obtain ⟨b, hb⟩ := N.plane_limit hw x h.inside.le
    have he : N.plane w x v a = c := ha
    have hl : N.plane w x v a + ‖v‖ ^ 2 ≤ 1 + 900 * ε := by
      rw [he]
      exact (add_le_add_left (show c ≤ N.plane w x v b from h.lower b) _).trans hb
    have hdist : ‖F.log x (N.site a) - v‖ ≤ 2 := by
      rw [N.plane_eq] at hl
      nlinarith [(hw a).2, F.small]
    have hax : F.d x (N.site a) ≤ 30 := by
      change ‖F.log x (N.site a)‖ ≤ _
      linarith [norm_sub_norm_le (F.log x (N.site a)) v,
        show ‖v‖ ≤ 2 from hz]
    have ha' : N.power w z a ≤ N.plane w x v a + ‖v‖ ^ 2 + 900 * ε := by
      have := (abs_le.mp (N.plane_bound w (by linarith : F.d x z ≤ 30) hax)).2
      change N.power w z a - (N.plane w x v a + ‖v‖ ^ 2) ≤ _ at this
      linarith
    intro j
    by_cases hj : F.d z (N.site j) ≤ 3
    · have hx : F.d x (N.site j) ≤ 30 := by linarith [F.tri x z (N.site j)]
      have hh := (abs_le.mp (N.plane_bound w (by linarith : F.d x z ≤ 30) hx)).1
      change _ ≤ N.power w z j - (N.plane w x v j + ‖v‖ ^ 2) at hh
      linarith [show c ≤ N.plane w x v j from h.lower j, F.positive]
    · have hp : 8 ≤ N.power w z j := by
        unfold power
        push Not at hj
        nlinarith [(hw j).2]
      linarith [F.positive]
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := h.three
  let S : Finset V := {i, j, k}
  have hS : S.card = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  have hA (a : V) (ha : a ∈ S) : active a := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  let T : N.Face w := ⟨S, hS, z, fun a ha => hn a (hA a ha)⟩
  have hr : F.d x T.center ≤ 6 := by
    have h₁ := N.near_dist hw (by linarith [F.small] : 2000 * ε ≤ 1) (hn i hi)
    have h₂ := T.radius hw (i := i) (show i ∈ S by simp [S])
    linarith [F.tri x z (N.site i), F.tri x (N.site i) T.center, F.comm (N.site i) T.center]
  refine ⟨T, hr, fun a => ⟨fun ha => ?_, hA a⟩⟩
  have hc (b : V) (hb : active b) : N.close w z (N.power w z i) (10 ^ 11 * ε) b := by
    have hd := N.near_dist hw (by linarith [F.small] : 2000 * ε ≤ 1) (hn b hb)
    refine ⟨by linarith, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hn b hb i, hn i hi b, F.positive]
  change a ∈ S
  by_contra hne
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  exact hs _ _ _ _ _ _ hij hik hjk hne.1 hne.2.1 hne.2.2
    (hc i hi) (hc j hj) (hc k hk) (hc a ha)

theorem vertex_cover [Finite V] (hw : Good w) (hs : N.protectedSites w) (i : V) :
    ∃ T : N.Face w, ∃ j, T.vertex j = i := by
  obtain ⟨v, c, h⟩ := N.find_peak hw (N.site i)
  obtain ⟨T, _, hT⟩ := face_at_peak hw hs h
  refine ⟨T, T.mem_iff.mp ((hT i).mp ?_)⟩
  obtain ⟨j, hj⟩ := h.upper 0 (by simp)
  simp only [inner_zero_left, mul_zero, sub_zero] at hj
  have hi : N.power w (N.site i) i ≤ N.power w (N.site i) j := by
    by_cases he : i = j
    · rw [he]
    unfold power
    rw [F.self]
    nlinarith [N.sep _ _ he, (hw i).1, (hw j).2]
  refine le_antisymm ?_ (h.lower i)
  simpa only [chart, F.log_self, inner_zero_right, mul_zero, sub_zero] using hi.trans hj

theorem convex_cover [Finite V] (hw : Good w) (hs : N.protectedSites w) (x : X) :
    ∃ T : N.Face w, F.d x T.center ≤ 6 ∧
      (0 : ℂ) ∈ convexHull ℝ (range (fun j => N.chart x (T.vertex j))) := by
  obtain ⟨v, c, h⟩ := N.find_peak hw x
  obtain ⟨T, hr, hT⟩ := face_at_peak hw hs h
  exact ⟨T, hr, h.hull (fun i hi => T.mem_iff.mp ((hT i).mp hi))⟩

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
