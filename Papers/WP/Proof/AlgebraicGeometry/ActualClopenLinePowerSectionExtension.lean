import Papers.WP.Proof.AlgebraicGeometry.ActualClopenCoefficientExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage

/-! Genuine framed power sections extend by zero from an actual
clopen component and retain their exact nonvanishing open there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
  (hc : IsClosed (Set.range f)) {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev C := actualClopenComplement f hc
private abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev res {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) :=
  openCoefficientRestriction h

omit [IsOpenImmersion f] in
private theorem restriction_zero_on_complement {U V : X.Opens} (h : V ≤ U) (z : Γ(X, U))
    (hz : res (inf_le_right : C f hc ⊓ U ≤ U) z = 0) :
    res (inf_le_right : C f hc ⊓ V ≤ V) (res h z) = 0 := by
  let k : C f hc ⊓ V ≤ C f hc ⊓ U := inf_le_inf_left _ h
  have hh := congrArg (res k) hz
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans, map_zero] at hh
  rwa [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

set_option maxHeartbeats 1200000 in
-- Descend the coefficient equations by joint detection on the actual two clopen pieces.
/-- A section of a true pulled-back line power on a clopen component
extends to the same original power and vanishes on the complement. -/
theorem actualClopenLinePowerSection_exists_extension {d : ℕ}
    (s : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f) d) :
    ∃ t : actualZariskiLinePowerSections O u d,
      actualZariskiLinePowerSections_pullback O u f d t = s ∧
        ∀ i, res (inf_le_right : C f hc ⊓ W O i ≤ W O i) (t.val i) = 0 := by
  choose c h using fun i => ExistsUnique.exists (actualClopenCoefficient_existsUnique f hc
    (W O i) (s.val i))
  let t : actualZariskiLinePowerSections O u d := ⟨c, by
    intro i j
    let T := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
    let l : T ≤ W O i := inf_le_inf_left _ inf_le_left
    let r : T ≤ W O j := inf_le_inf_left _ inf_le_right
    let k : T ≤ O i ⊓ O j := inf_le_right
    change (res l) (c i) = res k (u i j ^ d) * res r (c j)
    apply actualClopenCoefficient_ext f hc T
    · have hRes {V U : X.Opens} (e : V ≤ U) (x : Γ(X, U)) :
          f.app V (res e x) = res (f.preimage_mono e) (f.app U x) :=
        ConcreteCategory.congr_hom (f.naturality (homOfLE e).op) x
      rw [map_mul, hRes l, hRes k, hRes r, (h i).1, (h j).1, map_pow]
      exact s.property i j
    · rw [map_mul, restriction_zero_on_complement f hc l (c i) (h i).2,
        restriction_zero_on_complement f hc r (c j) (h j).2, mul_zero]⟩
  exact ⟨t, Subtype.ext (funext fun i => (h i).1), fun i => (h i).2⟩

/-- The nonvanishing of an actual original clopen extension is
precisely the image of the original nonvanishing open of its source. -/
theorem actualClopenLinePowerSection_extension_nonvanishing {d : ℕ}
    (s : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f) d)
    (t : actualZariskiLinePowerSections O u d)
    (ht : actualZariskiLinePowerSections_pullback O u f d t = s)
    (h₀ : ∀ i, res (inf_le_right : C f hc ⊓ W O i ≤ W O i) (t.val i) = 0) :
    actualZariskiLinePowerSections_nonvanishing O u t =
      f ''ᵁ actualZariskiLinePowerSections_nonvanishing (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u f) s := by
  have hSupp : actualZariskiLinePowerSections_nonvanishing O u t ≤ f.opensRange := by
    intro x hx
    by_contra h
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    change x ∈ X.basicOpen (t.val i) at hi
    have hh : x ∈ C f hc ⊓ W O i ⊓ X.basicOpen (t.val i) :=
      ⟨⟨h, X.basicOpen_le _ hi⟩, hi⟩
    rw [← X.basicOpen_res (f := t.val i) (homOfLE (inf_le_right : C f hc ⊓ W O i ≤ W O i)).op] at hh
    change x ∈ X.basicOpen (res (inf_le_right : C f hc ⊓ W O i ≤ W O i) (t.val i)) at hh
    rw [h₀, X.basicOpen_zero] at hh
    exact hh
  rw [← ht, actualZariskiLinePowerSections_nonvanishing_pullback,
    f.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hSupp]

end WP.AlgebraicGeometry.MarkedCurves
