import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedFieldFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionAffineNeighbourhoodSubordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedClosedPointChart

/-! The actual original closed fibre and point at a section on an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Y.IsSeparated]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

omit [IsLocallyNoetherian Y] [Y.IsSeparated] in
private theorem closedPoint_of_openLift {B D : CommRingCat.{0}} (v : Spec B ⟶ Y) [IsOpenImmersion v]
    (w : Spec D ⟶ Y) [IsOpenImmersion w] (hR : Set.range w ⊆ Set.range v)
    (t : Spec B) (ht : t.asIdeal.IsMaximal) (r : Spec D) (hr : w r = v t) : r.asIdeal.IsMaximal := by
  let u := IsOpenImmersion.lift v w hR
  have hu : u ≫ v = w := IsOpenImmersion.lift_fac _ _ _
  have he : u r = t := v.isOpenEmbedding.injective ((congrArg (fun g : Spec D ⟶ Y => g r) hu).trans hr)
  let : IsOpenImmersion (u ≫ v) := hu.symm ▸ inferInstanceAs (IsOpenImmersion w)
  let : IsOpenImmersion u := IsOpenImmersion.of_comp u v
  have hpre : u ⁻¹' ({t} : Set (Spec B)) = ({r} : Set (Spec D)) := by
    ext x
    change (u x = t) ↔ x = r
    rw [← he, u.isOpenEmbedding.injective.eq_iff]
  have hClosed : IsClosed ({t} : Set (Spec B)) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mpr ht
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal r).mp (hpre ▸ hClosed.preimage u.continuous)

set_option linter.unusedSectionVars false in
include hσ in
omit [IsLocallyNoetherian Y] in
/-- At an original point over the marked support and a closed affine base
point, the actual affine closed curve fibre retains its genuine section
and its original smooth-or-node alternative. -/
theorem actualOriginalSection_closedFibreChart_subordinate
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    {B : CommRingCat.{0}} (v : Spec B ⟶ Y) [IsOpenImmersion v]
    (p : ↥(pullback (q f σ) v)) (hp : ((pullback.snd (q f σ) v) p).asIdeal.IsMaximal)
    (h : c σ (pullback.fst (q f σ) v p) ∈ (σ.ker.support : Set X))
    (O : X.Opens) (hO : c σ (pullback.fst (q f σ) v p) ∈ O) :
    ∃ (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))
      (m : Ideal Γ(Y, σ ⁻¹ᵁ U.val)) (_ : m.IsMaximal),
      letI : Field (Γ(Y, σ ⁻¹ᵁ U.val) ⧸ m) := Ideal.Quotient.field m
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
      let g := Spec.map (f.appLE (σ ⁻¹ᵁ U.val) U.val hU)
      let s : Spec Γ(Y, σ ⁻¹ᵁ U.val) := ⟨m, inferInstance⟩
      ∃ (x : ↥(pullback i g)),
        pullback.snd i g x = Spec.map (σ.app U.val) s ∧
        c σ (pullback.fst (q f σ) v p) = σ ((U.property.preimage σ).fromSpec s) ∧
        (SmoothAt (pullback.fst i g) x ∨ Nonempty (NodeNeighbourhood (pullback.fst i g) x)) ∧ U.val ≤ O := by
  let z := pullback.fst (q f σ) v p
  let t := pullback.snd (q f σ) v p
  have htz : f (c σ z) = v t := congrArg (fun g : pullback (q f σ) v ⟶ Y => g p)
    (pullback.condition (f := q f σ) (g := v))
  rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq] at h
  obtain ⟨y, hy⟩ := h
  have hvy : y = v t := by
    rw [← htz, ← hy, ← Scheme.Hom.comp_apply, hσ]
    rfl
  let V : Y.affineOpens := ⟨v.opensRange, isAffineOpen_opensRange v⟩
  have hyV : y ∈ V.val := ⟨t, hvy.symm⟩
  have hyO : σ y ∈ O := hy.symm ▸ hO
  obtain ⟨U, hyU, hU, hUO, hUV⟩ := actualSection_affineNeighbourhood_subordinateMarkedOpen f σ hσ V O y hyV hyO
  let W := σ ⁻¹ᵁ U.val
  let hW := U.property.preimage σ
  let R := Γ(Y, W)
  let A := Γ(X, U.val)
  let r := hW.isoSpec.hom ⟨y, hyU⟩
  have hr : hW.fromSpec r = y := by
    change hW.fromSpec (hW.isoSpec.hom ⟨y, hyU⟩) = _
    rw [← Scheme.Hom.comp_apply, hW.isoSpec_hom_fromSpec]
    rfl
  have hRange : Set.range hW.fromSpec ⊆ Set.range v := by
    rw [hW.range_fromSpec]
    exact hUV
  let m := r.asIdeal
  let : m.IsMaximal := closedPoint_of_openLift v hW.fromSpec hRange t hp r (hr.trans hvy)
  let K := R ⧸ m
  let : Field K := Ideal.Quotient.field m
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  let g := Spec.map (f.appLE W U.val hU)
  let σ' := Spec.map (σ.app U.val)
  let : Algebra R A := actualAffineSectionAlgebra f σ U hU
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  have hσ' : σ' ≫ g = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ε.commutes))
  obtain ⟨x', hx'⟩ := actualAffineSection_closedFibrePoint_exists g σ' hσ' m
  have hFib : AtWorstNodal (pullback.fst i g) :=
    actualAffineMarkedFieldFibre_atWorstNodal f σ U hU i (hNodal K (i ≫ hW.fromSpec))
  have hz : c σ z = σ (hW.fromSpec r) := hy.symm.trans (congrArg σ hr.symm)
  exact ⟨U, hU, m, inferInstance, x', hx', hz, hFib x', hUO⟩

include hσ in
omit [IsLocallyNoetherian Y] in
/-- At an original point over the marked support and a closed affine base
point, the actual affine closed curve fibre retains its genuine section
and its original smooth-or-node alternative. -/
theorem actualOriginalSection_closedFibreChart
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    {B : CommRingCat.{0}} (v : Spec B ⟶ Y) [IsOpenImmersion v]
    (p : ↥(pullback (q f σ) v)) (hp : ((pullback.snd (q f σ) v) p).asIdeal.IsMaximal)
    (h : c σ (pullback.fst (q f σ) v p) ∈ (σ.ker.support : Set X)) :
    ∃ (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))
      (m : Ideal Γ(Y, σ ⁻¹ᵁ U.val)) (_ : m.IsMaximal),
      letI : Field (Γ(Y, σ ⁻¹ᵁ U.val) ⧸ m) := Ideal.Quotient.field m
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
      let g := Spec.map (f.appLE (σ ⁻¹ᵁ U.val) U.val hU)
      let s : Spec Γ(Y, σ ⁻¹ᵁ U.val) := ⟨m, inferInstance⟩
      ∃ (x : ↥(pullback i g)),
        pullback.snd i g x = Spec.map (σ.app U.val) s ∧
        c σ (pullback.fst (q f σ) v p) = σ ((U.property.preimage σ).fromSpec s) ∧
        (SmoothAt (pullback.fst i g) x ∨ Nonempty (NodeNeighbourhood (pullback.fst i g) x)) := by
  obtain ⟨U, hU, m, hm, x, hx, hz, hPoint, _⟩ :=
    actualOriginalSection_closedFibreChart_subordinate f σ hσ hNodal v p hp h ⊤ trivial
  exact ⟨U, hU, m, hm, x, hx, hz, hPoint⟩

end WP.AlgebraicGeometry.MarkedCurves
