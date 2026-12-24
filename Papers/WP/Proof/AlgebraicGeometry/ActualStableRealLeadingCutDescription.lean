import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTwists

/-! Geometric labels on retained components and the marked fibre of a physical cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

def volumeAt (a : ℕ × List ℝ) : ℝ≥0∞ :=
  if 2 < 2 * a.1 + a.2.length then
    actualWPModuliMeasure a.1 a.2.length a.2.get univ
  else 0

theorem volumeAt_mass (g : ℕ) (L : List ℝ) :
    L.prod * (volumeAt (g, L)).toReal = mass g L := by
  unfold mass volumeAt
  split <;> simp_all

theorem volumeAt_ofFn (g : ℕ) (L : Fin n → ℝ) (h : 2 < 2 * g + n) :
    volumeAt (g, List.ofFn L) = actualWPModuliMeasure g n L univ := by
  generalize he : List.ofFn L = R
  have hl : n = R.length := by rw [← he, List.length_ofFn]
  subst n
  have he' : R.get = L := List.ofFn_injective ((List.ofFn_get R).trans he.symm)
  unfold volumeAt
  dsimp only
  rw [ite_eq_left h, he']

structure Description where
  necks : List ℝ
  children : List (ℕ × List ℝ)

def Description.content (D : Description) : ℝ≥0∞ :=
  (D.children.map volumeAt).prod * (D.necks.map ENNReal.ofReal).prod

theorem Description.content_of_unstable (D : Description)
    (h : ∃ a ∈ D.children, ¬ WP.Stable a.1 a.2.length) : D.content = 0 := by
  obtain ⟨a, ha, hs⟩ := h
  have he : volumeAt a = 0 := ite_eq_right hs
  have hz : 0 ∈ D.children.map volumeAt := List.mem_map.mpr ⟨a, ha, he⟩
  rw [Description.content, List.prod_eq_zero hz, zero_mul]

namespace Fixed

variable {S : Fixed} {m r : ℕ} {E : Type} [MeasurableSpace E]

def labelsOf (Z : Fin m → Fixed) (x : PositiveLengths r) : Description :=
  ⟨List.ofFn x.val, List.ofFn (fun i => ((Z i).g, List.ofFn (Z i).L))⟩

theorem content_labelsOf (Z : Fin m → Fixed) (x : PositiveLengths r) :
    (labelsOf Z x).content = box Z x := by
  unfold labelsOf Description.content box
  simp only [List.map_ofFn, List.prod_ofFn, comp_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    (volumeAt_ofFn _ _ (Z i).hs).trans (Z i).measure_volume.symm

def Fibre (H : Subgroup S.G) (D : Description) (η : Measure S.X) : Prop :=
  ∃ (m r : ℕ) (Z : Fin m → Fixed) (x : PositiveLengths r),
    D = labelsOf Z x ∧
    ∃ (e : groups Z × (Fin r → ℤ) ≃ H) (shift : groups Z → labels Z → Fin r → ℝ)
      (p : twists Z r → S.X), MeasurePreserving p (input Z r) η ∧
      ∀ a n t y, p (shift a y + physicalTwistPeriodVector x n + t, a • y) =
        e (a, n) • p (t, y)

theorem Fibre.lintegral {H : Subgroup S.G} {D : Description} {η : Measure S.X}
    (h : Fibre H D η) (w : S.X → ℝ≥0∞) (hw : Measurable w)
    (hs : ∀ p, (∑' a : H, w (a • p)) = 1) :
    (∫⁻ p, w p ∂η) = D.content := by
  obtain ⟨m, r, Z, x, rfl, e, sh, p, hp, hv⟩ := h
  rw [← hp.lintegral_comp hw, content_labelsOf]
  apply twist_weight Z x sh (w ∘ p) (hw.comp hp.measurable)
  intro t y
  rw [← hs (p (t, y)), ← e.tsum_eq (fun a : H => w (a • p (t, y))), ENNReal.tsum_prod']
  simp only [comp_apply, hv]

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
