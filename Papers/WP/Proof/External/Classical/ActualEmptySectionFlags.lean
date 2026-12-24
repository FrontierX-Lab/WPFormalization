import Papers.WP.Proof.External.Classical.ActualGeometricCartierPower

/-! Above the dimension of a curve, one may still produce genuine
Cartier flags. Two disjoint members give the empty scheme, and further
restrictions take place on that scheme itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
open scoped Topology

variable {L : W.Modules} {t : T ⟶ W} {d a m : ℕ}

theorem extend_empty (h : TwoLineFlag L L a 0 t) [IsEmpty T] (r : ℕ) :
    TwoLineFlag L L (a + r) 0 t := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have he := TwoLineFlag.left t (𝟙 T) ih inferInstance (cartier_empty _) ⟨empty_module_iso _ _⟩
    rwa [Category.id_comp] at he

include q in
theorem empty_curve_flag [IsProper q] [Infinite K] [IsIntegral T] [IsClosedImmersion t]
    (h : TwoLineFlag L L a 0 t) (hl : HasSectionCover L)
    (d : topologicalKrullDim T ≤ 1) (m : ℕ) :
    ∃ C : SurfacePointCut q, TwoLineFlag L L (a + (m + 2)) 0 C.i ∧ C.rank = 0 := by
  let p := genericPoint ↥T
  have hf := hl.pullback t
  obtain ⟨R, a, ca, ⟨da⟩, hp⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated p
  let V : T.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨S, b, cb, ⟨db⟩, _, hv⟩ :=
    exists_moving_divisor_in_chart (q := t ≫ q) hf.frames hf.generated (𝟙 T) d V p hp
  have hd : Disjoint (Set.range a) (Set.range b) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact (hv ⟨⟨u, rfl⟩, hu'⟩) hu
  have ha := hf.frames.ideal_equations da
  have hb := hf.frames.ideal_equations db
  let u := pullback.fst a b
  let v := pullback.snd a b
  have hw : u ≫ a = v ≫ b := pullback.condition
  let _ : IsEmpty ↥(pullback a b : Scheme.{0}) := ⟨fun p => by
    have hp : a (u p) ∈ Set.range b :=
      ⟨v p, by rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]⟩
    exact Set.disjoint_left.mp hd ⟨u p, rfl⟩ hp⟩
  have hu := cartier_empty u
  have hk : u.ker = b.ker.comap a := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion b a
  let _ := cartierBeta_isIso_of_regular_local_equations b u a v hw hk hb hu
  let e : (Scheme.Modules.pullback (a ≫ t)).obj L ≅ ideal u :=
    ((Scheme.Modules.pullbackComp a t).app L).symm ≪≫
      (Scheme.Modules.pullback a).mapIso db ≪≫
      asIso (WP.Geometry.SectionConormal.Comparison.beta b u a v hw)
  let z := u ≫ a ≫ t
  let _ : IsFinite (z ≫ q) := actualProperZeroDimensional_isFinite _
    (topologicalKrullDim_zero_of_discreteTopology _)
  let C : SurfacePointCut q := ⟨_, z, inferInstance, inferInstance⟩
  let _ : Subsingleton C.functions := inferInstanceAs (Subsingleton Γ(pullback a b, ⊤))
  refine ⟨C, ?_, C.functions_finite_rank.2.symm.trans Module.finrank_zero_of_subsingleton⟩
  have h₁ := (h.left_of_ideal hl.frames da).left_of_ideal hl.frames e
  have h₂ := extend_empty h₁ m
  rw [show ∀ x : ℕ, x + 1 + 1 + m = x + (m + 2) from fun x => by omega] at h₂
  exact h₂


end GradedSections
end WP.NefFoundations
