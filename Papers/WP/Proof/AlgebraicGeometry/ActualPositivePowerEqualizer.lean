import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerIdealDetection
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Detecting equality of two relative morphisms by high powers on the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {S X Y : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated q]
    (f g : X ⟶ Y) (hf : f ≫ q = p) (hg : g ≫ q = p)

omit [IsSeparated q] in
private theorem kernelBound (a b : Over.mk p ⟶ Over.mk q)
    {T : Scheme.{0}} (k : T ⟶ X) (h : k ≫ a.left = k ≫ b.left) :
    (equalizer.ι a b).left.ker ≤ k.ker := by
  let l : Over.mk (k ≫ p) ⟶ Over.mk p := Over.homMk k
  have hl : l ≫ a = l ≫ b := Over.OverMorphism.ext h
  have ht : (equalizer.lift l hl).left ≫ (equalizer.ι a b).left = k :=
    congrArg Over.Hom.left (equalizer.lift_ι l hl)
  have h' := (equalizer.lift l hl).left.le_ker_comp (equalizer.ι a b).left
  rwa [ht] at h'

include hf hg in
/-- If every sufficiently high section vanishing on the maps into the equalizer is
zero, the two original morphisms agree, including their action on nilpotents. -/
theorem actualPositivePowerEqualizer_hom_ext {ι : Type} [Finite ι]
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hJ : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O u s)
    (m : ℕ)
    (detect : ∀ l, m ≤ l → ∀ s : actualZariskiLinePowerSections O u l,
      (∀ (T : Scheme.{0}) (k : T ⟶ X), k ≫ f = k ≫ g →
        ∀ i, k.app ((⊤ : X.Opens) ⊓ O i) (s.val i) = 0) → s = 0) : f = g := by
  let a : Over.mk p ⟶ Over.mk q := Over.homMk f hf
  let b : Over.mk p ⟶ Over.mk q := Over.homMk g hg
  let : IsSeparated (Over.mk q).hom := inferInstanceAs (IsSeparated q)
  let j := (equalizer.ι a b).left
  have hz : j.ker = ⊥ := by
    refine actualPositivePowerIdeal_eq_bot j.ker O u hO hJ hu m ?_ cover
    intro l hl s hs
    apply detect l hl s
    intro T k hk i
    let V : X.affineOpens := ⟨(⊤ : X.Opens) ⊓ O i, hO i⟩
    have h : j.ker ≤ k.ker := kernelBound p q a b k hk
    exact k.ideal_ker_le V (h V (hs i))
  let : IsClosedImmersion j :=
    inferInstanceAs (IsClosedImmersion (equalizer.ι a b).left)
  let : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hz
  exact (cancel_epi j).mp (congrArg Over.Hom.left (equalizer.condition a b))

end WP.AlgebraicGeometry
