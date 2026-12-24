import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusOneCompactParameters
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedPresentedAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAtlas

/-! Relative dimension on actual étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark

/-- A nonempty universal comparison with a chart of known dimension.
No global surjectivity hypothesis on that one comparison is needed. -/
def Witness (d : ℕ) (q : T ⟶ K) (G : StableMarkedCurveFamily T g n) : Prop :=
  ∃ (S : Scheme.{0}) (p : S ⟶ K) (F : StableMarkedCurveFamily S g n)
    (W : Scheme.{0}) (C : MarkedChartSpan q p G F W),
    SmoothOfRelativeDimension d p ∧ C.Universal ∧ Etale C.left ∧ Nonempty W

theorem Witness.eq {d e : ℕ} (h : Witness d q G) (hN : Normalized q G)
    [SmoothOfRelativeDimension e q] : e = d := by
  obtain ⟨S, p, F, W, C, hp, hc, hl, ⟨z⟩⟩ := h
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have hr : Etale C.right := hN p F C.flip (C.universal_flip hc)
  have : SmoothOfRelativeDimension 0 C.left :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp hl
  have : SmoothOfRelativeDimension 0 C.right :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp hr
  have hm : SmoothOfRelativeDimension e (C.left ≫ q) :=
    zero_add e ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + e) (C.left ≫ q)))
  rw [C.comm] at hm
  exact smoothRelativeDimension_eq_of_nonempty _ z e d hm
    (zero_add d ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + d) (C.right ≫ p))))

/-- Adding an ordered smooth point away from the previous markings gives one
additional parameter, provided the retained markings still give a stable curve. -/
theorem Witness.extra {d : ℕ} (D : StableMarkedCurveFamily T g (n + 1))
    (hD : SelectedChart.StaysStable Fin.castSuccEmb D)
    (h : Witness d q (actualStableSelectedMarks Fin.castSuccEmb D hD)) :
    Witness (1 + d) q D := by
  obtain ⟨S, p, F, W, C, hp, hc, hl, hw⟩ := h
  have := RationalGluing.parameter_dimension F
  exact ⟨parameter F, base F ≫ p, family F, W, MarkedChartSpan.Nodal.withExtra D F hD C,
    inferInstance, MarkedChartSpan.Nodal.universal_withExtra D F hD C hc, hl, hw⟩

theorem Witness.select {d m : ℕ} (hm : m ≤ n) (D : StableMarkedCurveFamily T g n)
    (hD : SelectedChart.StaysStable (Fin.castLEEmb hm) D)
    (h : ∀ E : StableMarkedCurveFamily T g m, Witness d q E) :
    Witness (d + (n - m)) q D := by
  induction n, hm using Nat.le_induction with
  | base => simpa using h D
  | succ n hn ih =>
    have hL := SelectedChart.stable_last (Fin.castLEEmb hn) D hD
    let E := actualStableSelectedMarks Fin.castSuccEmb D hL
    have hE : SelectedChart.StaysStable (Fin.castLEEmb hn) E := by
      intro A _ _ y
      exact hD A y
    rw [show d + (n + 1 - m) = 1 + (d + (n - m)) by omega]
    exact Witness.extra D hL (ih E hE)

theorem normalized_restrict (h : Normalized p F) (hr : 2 < 2 * g + n)
    (j : R ⟶ S) [IsOpenImmersion j] : Normalized (j ≫ p) (cartesianStableFamily F j) := by
  intro B b _ D W L hL
  obtain ⟨Y, ⟨u⟩, _⟩ := exists_actualStableChartPullback b p D F hr
  let C := MarkedChartSpan.represented u
  have hc : C.Universal := MarkedChartSpan.represented_universal u
  obtain ⟨e, he⟩ := restricted_iso C j hc L hL
  have := h b D C hc
  rw [← he]
  infer_instance

theorem normalized_atlas {ι : Type} {Y : ι → Model g n} (h : chartAtlas Y) (i : ι) :
    Normalized (Y i).ground (Y i).family := by
  intro B b _ D W L hL
  obtain ⟨P, C, hc, he, _⟩ := h (pointed b D)
  obtain ⟨e, hh, _⟩ := L.exists_iso (C i) hL (hc i)
  rw [← hh]
  have := he i
  infer_instance

/-- It suffices to meet the dimension test in every nonempty open of the given chart. -/
theorem dimension_of_witness {d : ℕ} (hr : 2 < 2 * g + n) [Smooth p]
    (h : Normalized p F)
    (hw : ∀ U : S.Opens, Nonempty U.toScheme →
      Witness d (U.ι ≫ p) (cartesianStableFamily F U.ι)) :
    SmoothOfRelativeDimension d p := by
  classical
  choose U m hx hU using actualSmooth_exists_fixedRelativeDimensionNeighbourhood p
  have hc : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top U (P := @SmoothOfRelativeDimension d) hc).mpr
  intro x
  have := hU x
  have he := Witness.eq (e := m x) (hw (U x) ⟨⟨x, hx x⟩⟩) (normalized_restrict h hr _)
  exact he ▸ hU x


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
