import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartesianPole

/-! The residue of an actual simple pole gives a degree-one projective map.
The vanishing criterion holds for arbitrary positive arithmetic genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable


variable {K : Type} [Field K] {Y Z : Scheme.{0}}
    (y : pt K ⟶ Y) [IsClosedImmersion y]
local notation "res" => openCoefficientRestriction
local notation "D" => actualSectionComplement y
local notation "o" => IsLocalRing.closedPoint K

open WP.Geometry.NonzeroProjectiveLine WP.AlgebraicGeometry.ProjectiveH1

variable (π : Y ⟶ pt K) (hy : y ≫ π = 𝟙 _) {V : Y.Opens}
include hy

omit [IsClosedImmersion y] in
theorem normalize_at (hx : y o ∈ V) (b : Γ(Y,V)) (hb : y.app V b ≠ 0) :
    ∃ c : Γ(Y,⊤), y.app V (b * res le_top c - 1) = 0 := by
  have ht : ⊤ ≤ y ⁻¹ᵁ V := by
    intro x _
    rw [Subsingleton.elim x (o)]
    exact hx
  have h : IsUnit (y.app V b) := by
    suffices ∀ (S : (pt K).Opens), S = ⊤ → ∀ a : Γ(pt K,S), a ≠ 0 → IsUnit a from
      this _ (top_unique ht) _ hb
    rintro _ rfl a ha
    let e := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    have hh := e.injective.ne ha
    rw [map_zero] at hh
    have hu := (isUnit_iff_ne_zero.mpr hh).map e.symm
    rw [RingEquiv.symm_apply_apply] at hu
    exact hu
  obtain ⟨d,hd⟩ := h
  let t := res ht (↑(d⁻¹) : Γ(pt K,y ⁻¹ᵁ V))
  have hp : y.appTop (π.appTop t) = t := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,hy,Scheme.Hom.id_appTop]
    rfl
  refine ⟨π.appTop t,?_⟩
  have hres : y.app V (res le_top (π.appTop t)) =
      res (le_top : y ⁻¹ᵁ V ≤ ⊤) (y.appTop (π.appTop t)) :=
    ConcreteCategory.congr_hom (y.naturality (homOfLE (le_top : V ≤ ⊤)).op) _
  rw [map_sub,map_mul,hres,hp,← hd,map_one]
  dsimp only [t]
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans,
    openCoefficientRestriction_refl, RingHom.id_apply, Units.mul_inv, sub_self]

set_option maxHeartbeats 1800000 in
-- Normalize by a ground scalar and use the scheme-theoretic fibre over infinity.
theorem pole_numerator [IsIntegral Y] [IsProper π] (hd : topologicalKrullDim Y = 1)
    (hg : ¬ Subsingleton (nativeStructureCohomology π 1))
    (hV : IsAffineOpen V) (hx : y o ∈ V) (t : Γ(Y,V)) (hr : IsRegular t)
    (he : RingHom.ker (y.app V).hom = Ideal.span {t}) (b : Γ(Y,V)) (w : Γ(Y,D))
    (hw : res (inf_le_left : V ⊓ D ≤ V) t * res inf_le_right w = res inf_le_left b) :
    y.app V b = 0 := by
  by_contra hb
  obtain ⟨c,hc⟩ := normalize_at y π hy hx b hb
  have hdiv : b * res le_top c - 1 ∈ Ideal.span {t} := by
    rw [← he]
    exact hc
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hdiv
  have ha' : 1 + t * a = b * res le_top c := by rw [← ha,add_sub_cancel]
  let s : ActualMarkSimplePole y ⊤ := {
    U := ⟨V,hV⟩
    inside := le_top
    covers := by
      rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim x (o)]
      exact hx
    t := t
    regular := hr
    generator := by rw [Scheme.Hom.ker_apply]; exact he
    basic := zero_open y hV hx t he
    a := a
    f := res inf_le_right w * res inf_le_left c
    pole := by
      change res (inf_le_left : V ⊓ D ≤ V) t *
        res (inf_le_inf_right D le_top) (res inf_le_right w * res inf_le_left c) =
          res inf_le_left (1 + t * a)
      rw [ha']
      simp only [map_mul,← RingHom.comp_apply,← openCoefficientRestriction_trans]
      rw [← mul_assoc,hw] }
  obtain ⟨e,hπ,_⟩ := s.exists_projectiveIso (𝟙 Y) π y hd (by simp) (IsPullback.id_vert y)
    hy (by exact hV)
  let φ := (nativeStructureCohomologyIso π (lineStructureMorphism K) e hπ 1).toEquiv
  exact hg (φ.subsingleton_congr.mp (line_native_H1_subsingleton K))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
