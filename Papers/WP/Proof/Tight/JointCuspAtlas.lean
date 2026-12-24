import Papers.WP.Proof.Tight.JointCuspPassage
import Papers.WP.Proof.Tight.JointCuspFold
import Papers.WP.Proof.Tight.JointCuspInnermost
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLiftLineIntersectionCount

/-! A real lift of a chamber with boundary at height zero takes distinct
components of the lifted transverse curve to disjoint planar crosscuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.CuspAtlas
open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.Representation
open WP.V5.BoundaryRelabelProposal CuspRun CuspHits CuspReturning CuspSecant CuspPassage

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
local notation "B" => CuspGuard.singleton b.val
variable (c : Vertex Γ (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ))
local notation "C₀" => componentRegion Γ (B) c
local notation "π" => projection Γ
local notation "τ" => b.val.period

def Coordinates : Prop :=
  (∀ s, H (b.val.axis s) = (s : ℂ)) ∧
    (∀ z ∈ (C₀), 0 < (H z).im) ∧
    (∀ z ∈ frontier (C₀), (H z).im = 0) ∧
    (∀ z, H ((b.val.deck : PSL2) • z) = H z + ((τ) : ℂ)) ∧
    ∀ z w, H z = H w → ∃ d : Deck Γ, (d : PSL2) • z = w ∧
      componentAction Γ (B) d c = c ∧ ∀ u, H ((d : PSL2) • u) = H u

def Port (d : Deck Γ) (s t : ℝ) : Prop :=
  Through c (lift a d) s t ∧ Clear a b s t

def Span (d : Deck Γ) (s t : ℝ) : Set ℂ := (H ∘ lift a d) '' Icc s t

def Endset (d : Deck Γ) (s t : ℝ) : Set ℂ :=
  {H (lift a d s), H (lift a d t)}

def Edge (x y : ℝ) : Prop :=
  x < y ∧ ∃ (d : Deck Γ) (s t : ℝ), Port a b c d s t ∧ Endset a H d s t = {(x : ℂ), (y : ℂ)}

lemma moved (d e : Deck Γ) (s : ℝ) :
    lift a (d * e) s = (d : PSL2) • lift a e s := by
  simp only [lift, Subgroup.coe_mul, mul_smul]

lemma through_move (d e : Deck Γ) (hd : componentAction Γ (B) d c = c) (s t : ℝ)
    (h : Through c (lift a e) s t) : Through c (lift a (d * e)) s t := by
  have he (r : ℝ) : lift a (d * e) r ∈ (C₀) ↔ lift a e r ∈ (C₀) := by
    conv_lhs => rw [moved, ← hd, componentRegion_move]
    exact (isometry_smul ℍ (d : PSL2)).injective.mem_set_image
  exact ⟨h.1, mt (he _).mp h.2.1, mt (he _).mp h.2.2.1,
    fun r hr => (he r).mpr (h.2.2.2 r hr)⟩

lemma ends_eq (d e : Deck Γ) (s t u v : ℝ)
    (hd : Through c (lift a d) s t) (he : Through c (lift a e) u v)
    (h : (range (lift a d) ∩ range (lift a e)).Nonempty) :
    Endset a H d s t = Endset a H e u v := by
  have hr (g : Deck Γ) : range (lift a g) =
      (fun x : ℍ => (g : PSL2) • x) '' range a.val.axis := by
    rw [← range_comp]
    rfl
  obtain ⟨z, h₁, h₂⟩ := h
  have h' : range (lift a d) = range (lift a e) :=
    (hr d).trans ((original_simple_axis_lift_lines_eq_of_meet a d e
      ((hr d).subset h₁) ((hr e).subset h₂)).trans (hr e).symm)
  have h'' : {lift a d s, lift a d t} = ({lift a e u, lift a e v} : Set ℍ) := by
    rw [← endpoints c _ (iso a d) _ _ hd, ← endpoints c _ (iso a e) _ _ he, h']
  simpa only [image_insert_eq, image_singleton, Endset] using congrArg (Set.image H) h''

theorem disjoint (hH : Coordinates b c H) (d e : Deck Γ) (s t u v : ℝ)
    (hd : Port a b c d s t) (he : Port a b c e u v)
    (h : (Span a H d s t ∩ Span a H e u v).Nonempty) :
    Endset a H d s t = Endset a H e u v := by
  obtain ⟨_, ⟨r, _, hr⟩, ⟨w, _, hw⟩⟩ := h
  obtain ⟨g, hg, hc, h₀⟩ := hH.2.2.2.2 _ _ (hr.trans hw.symm)
  have h' := ends_eq a b c H (g * d) e s t u v
    (through_move a b c g d hc _ _ hd.1) he.1
    ⟨_, ⟨r, (moved a g d r).trans hg⟩, mem_range_self w⟩
  simpa only [Endset, moved, h₀] using h'

lemma endpoint_mem (d : Deck Γ) (s t : ℝ) (h : Port a b c d s t) :
    Endset a H d s t ⊆ Span a H d s t := by
  rintro _ (rfl | h')
  · exact ⟨s, left_mem_Icc.mpr h.1.1.le, rfl⟩
  exact ⟨t, right_mem_Icc.mpr h.1.1.le, (Set.mem_singleton_iff.mp h').symm⟩

lemma ordered {x y u v : ℝ} (h : x < y) (h' : u < v)
    (he : ({(x : ℂ), (y : ℂ)} : Set ℂ) = {(u : ℂ), (v : ℂ)}) : (x, y) = (u, v) := by
  have hx : (x : ℂ) ∈ ({(u : ℂ), (v : ℂ)} : Set ℂ) := he ▸ by simp
  have hy : (y : ℂ) ∈ ({(u : ℂ), (v : ℂ)} : Set ℂ) := he ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj] at hx hy
  grind

theorem distinct (hH : Coordinates b c H) (x y u v : ℝ)
    (h : Edge a b c H x y) (h' : Edge a b c H u v) (hn : (x, y) ≠ (u, v)) :
    {x, y} ∩ ({u, v} : Set ℝ) = ∅ := by
  obtain ⟨hxy, d, s, t, hd, hx⟩ := h
  obtain ⟨huv, e, p, q, he, hu⟩ := h'
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro r ⟨hr, hr'⟩
  apply hn
  apply ordered hxy huv
  rw [← hx, ← hu]
  apply disjoint a b c H hH d e s t p q hd he
  refine ⟨(r : ℂ), endpoint_mem a b c H d s t hd ?_, endpoint_mem a b c H e p q he ?_⟩
  · rw [hx]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj] using hr
  rw [hu]
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj] using hr'

end WP.V5.GenuineChildCut.CuspAtlas
end
