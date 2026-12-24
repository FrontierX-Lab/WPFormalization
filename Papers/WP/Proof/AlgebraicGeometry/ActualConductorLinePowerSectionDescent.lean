import Papers.WP.Proof.AlgebraicGeometry.ActualConductorSectionPushout
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorAffineSections
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRing
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! Exact original framed sections descend uniquely across the actual
conductor square when the two genuine sets of values agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X N D B : Scheme.{0}} (f : N ⟶ X) (g : D ⟶ X) (a : B ⟶ N) (b : B ⟶ D)
  (h : a ≫ f = b ≫ g)
  (hS : ActualConductorSectionPullback a b f g h)

private abbrev branch (U : X.Opens) :=
  a.appLE (f ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) le_rfl
private abbrev residue (U : X.Opens) :=
  b.appLE (g ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) (by rw [h]; exact le_rfl)

include hS in
/-- The true ring-section pullback identifies each original coefficient
with the unique pair of compatible coefficients on the conductor square. -/
theorem actualConductorSections_existsUnique (U : X.Opens)
    (x : Γ(N, f ⁻¹ᵁ U)) (y : Γ(D, g ⁻¹ᵁ U))
    (hc : branch f a U x = residue f g a b h U y) :
    ∃! c : Γ(X, U), f.app U c = x ∧ g.app U c = y := by
  have hp := (hS U).map (forget CommRingCat)
  obtain ⟨c, hc₁, hc₂⟩ := Types.exists_of_isPullback hp x y hc
  exact ⟨c, ⟨hc₁, hc₂⟩, fun z hz =>
    Types.ext_of_isPullback hp (hz.1.trans hc₁.symm) (hz.2.trans hc₂.symm)⟩

include hS in
private theorem originalCoefficients_ext (U : X.Opens) {x y : Γ(X, U)}
    (hf : f.app U x = f.app U y) (hg : g.app U x = g.app U y) : x = y :=
  Types.ext_of_isPullback ((hS U).map (forget CommRingCat)) hf hg

variable {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev T (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev res {Y : Scheme.{0}} {U V : Y.Opens} (k : V ≤ U) :=
  (Y.presheaf.map (homOfLE k).op).hom

private theorem pullback_coefficient_compat {Y : Scheme.{0}} (m : Y ⟶ X) {d : ℕ}
    (s : actualZariskiLinePowerSections (fun i => m ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u m) d)
    (c : ∀ i, Γ(X, W O i)) (hc : ∀ i, m.app (W O i) (c i) = s.val i) (i j : ι) :
    m.app (T O i j) (res (inf_le_inf_left _ inf_le_left) (c i)) =
      m.app (T O i j) (res inf_le_right (u i j ^ d) *
        res (inf_le_inf_left _ inf_le_right) (c j)) := by
  let l : T O i j ≤ W O i := inf_le_inf_left _ inf_le_left
  let r : T O i j ≤ W O j := inf_le_inf_left _ inf_le_right
  let k : T O i j ≤ O i ⊓ O j := inf_le_right
  have hRes {V U : X.Opens} (e : V ≤ U) (x : Γ(X, U)) :
      m.app V (res e x) = res (m.preimage_mono e) (m.app U x) :=
    ConcreteCategory.congr_hom (m.naturality (homOfLE e).op) x
  change m.app (T O i j) (res l (c i)) =
    m.app (T O i j) (res k (u i j ^ d) * res r (c j))
  rw [map_mul, hRes l, hRes k, hRes r, hc i, hc j, map_pow]
  exact s.property i j

include hS

set_option maxHeartbeats 1450000 in
-- Glue each exact original coefficient and use joint detection on overlaps.
/-- Compatible true sections on the normalization and the finite
singular subscheme descend uniquely to an actual global section of
the same power on the original curve. -/
theorem actualConductorLinePowerSection_existsUnique {d : ℕ}
    (s : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f) d)
    (t : actualZariskiLinePowerSections (fun i => g ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u g) d)
    (hCompat : ∀ i, branch f a (W O i) (s.val i) = residue f g a b h (W O i) (t.val i)) :
    ∃! z : actualZariskiLinePowerSections O u d,
      actualZariskiLinePowerSections_pullback O u f d z = s ∧
        actualZariskiLinePowerSections_pullback O u g d z = t := by
  choose c hc using fun i => ExistsUnique.exists
    (actualConductorSections_existsUnique f g a b h hS (W O i) _ _ (hCompat i))
  let z : actualZariskiLinePowerSections O u d := ⟨c, by
    intro i j
    apply originalCoefficients_ext f g a b h hS (T O i j)
    · exact pullback_coefficient_compat O u f s c (fun k => (hc k).1) i j
    · exact pullback_coefficient_compat O u g t c (fun k => (hc k).2) i j⟩
  refine ⟨z, ⟨Subtype.ext (funext fun i => (hc i).1),
    Subtype.ext (funext fun i => (hc i).2)⟩, ?_⟩
  intro z' hz'
  apply Subtype.ext
  funext i
  apply originalCoefficients_ext f g a b h hS (W O i)
  · exact (congrArg (fun v => v.val i) hz'.1).trans (hc i).1.symm
  · exact (congrArg (fun v => v.val i) hz'.2).trans (hc i).2.symm

omit hS in
open WP.Geometry.Prestable in
/-- The true nodal normalization and reduced singular scheme determine
an original power section exactly when their original values on the
normalized conductor agree on every original frame. -/
theorem actualNodalConductorLinePowerSection_existsUnique
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (hNodal : AtWorstNodal q)
    {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ} :
    let f := (actualGenericStalkCoproductMap X).fromNormalization
    let g := actualNodalSingularι q
    let a := pullback.fst f g
    let b := pullback.snd f g
    let h : a ≫ f = b ≫ g := pullback.condition
    ∀ (s : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u f) d)
      (t : actualZariskiLinePowerSections (fun i => g ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u g) d),
      (∀ i, branch f a (W O i) (s.val i) = residue f g a b h (W O i) (t.val i)) →
      ∃! z : actualZariskiLinePowerSections O u d,
        actualZariskiLinePowerSections_pullback O u f d z = s ∧
          actualZariskiLinePowerSections_pullback O u g d z = t := by
  intro f g a b h s t hCompat
  exact actualConductorLinePowerSection_existsUnique f g a b h
    (actualNodalNormalizedConductor_sectionPullback q hNodal) O u s t hCompat

end WP.AlgebraicGeometry.MarkedCurves
