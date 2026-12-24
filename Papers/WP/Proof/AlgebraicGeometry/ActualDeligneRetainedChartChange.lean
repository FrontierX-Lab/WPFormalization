import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetMark
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierBaseChange

/-! Comparison of local parameters after arbitrary local change of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Prestable
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

variable {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {z : Fin (n + 1)} (c : Chart F z)
    {U : F.prestable.curve.affineOpens} (k : U ≤ c.U) (hs : sectionAt F z ⁻¹ᵁ U.val = ⊤)

local notation "res" => openCoefficientRestriction
local notation "rk" => res (k : Subtype.val U ≤ Subtype.val (Chart.U c))

theorem smaller_ideal : (sectionAt F z).ker.ideal U = Ideal.span {rk c.t} := by
  rw [← (sectionAt F z).ker.map_ideal k, c.equation, Ideal.map_span, Set.image_singleton]
  rfl

theorem smaller_regular : IsLeftRegular (rk c.t) := by
  let X := F.prestable.curve
  let D := Γ(X,c.U.val)
  let T := Γ(X,U.val)
  have hf : (rk).Flat := by
    have h' : U.val ≤ (𝟙 X) ⁻¹ᵁ c.U.val := k
    simpa [Scheme.Hom.appLE] using Scheme.Hom.flat_appLE (𝟙 X) c.U.property U.property h'
  let : Algebra D T := (rk).toAlgebra
  let : Module.Flat D T := (RingHom.flat_algebraMap_iff (R := D) (S := T)).mp hf
  have hr := isRegular_iff_mem_nonZeroDivisors.mp
    (show IsRegular c.t from ⟨c.regular,c.regular.right_of_commute (fun _ => Commute.all _ _)⟩)
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hr

def shrink : Chart F z where
  i := c.i
  j := c.j
  U := U
  hi := (show U.val ≤ c.U.val from k).trans c.hi
  hj := (show U.val ≤ c.U.val from k).trans c.hj
  contains := hs
  t := rk c.t
  equation := c.smaller_ideal k
  regular := c.smaller_regular k
  factor := by
    obtain ⟨w,hw,he⟩ := c.factor
    have e := congrArg (rk) he
    rw [map_mul, ← RingHom.comp_apply, ← openCoefficientRestriction_trans] at e
    exact ⟨rk w,hw.map (rk),e⟩

private theorem associate {D : Type} [CommRing D] (t s : D)
    (hr : IsLeftRegular t) (he : Ideal.span {s} = Ideal.span {t}) :
    ∃ u : Dˣ, s = t * u := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (he ▸
    show s ∈ Ideal.span {s} from Ideal.subset_span rfl)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (he.symm ▸
    show t ∈ Ideal.span {t} from Ideal.subset_span rfl)
  have h₁ : a * b = 1 := by
    apply hr
    change t * (a * b) = t * 1
    rw [← mul_assoc, ← ha, ← hb, mul_one]
  exact ⟨⟨a,b,h₁,(mul_comm _ _).trans h₁⟩,ha⟩

theorem inside [IsLocalRing R] (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (z : Fin (n + 1)) (V : F.prestable.curve.Opens) (hv : sectionAt F z ⁻¹ᵁ V = ⊤) :
    ∃ c : Chart F z, c.U.val ≤ V := by
  obtain ⟨c⟩ := chart_exists F z
  let x := IsLocalRing.closedPoint R
  have hx : sectionAt F z x ∈ V ⊓ c.U.val := by
    exact ⟨show x ∈ sectionAt F z ⁻¹ᵁ V by rw [hv]; trivial,
      show x ∈ sectionAt F z ⁻¹ᵁ c.U.val by rw [c.contains]; trivial⟩
  obtain ⟨U,hU,hu,h⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨c.shrink (U := ⟨U,hU⟩) (h.trans inf_le_right)
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hu), h.trans inf_le_left⟩

variable {T : Type} [CommRing T] (t : pt T ⟶ pt R)

local notation "G" => cartesianStableFamily F t
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t

theorem after [IsLocalRing T] :
    ∃ b : Chart G z, b.U.val ≤ f ⁻¹ᵁ c.U.val := by
  apply inside
  apply top_unique
  intro x _
  change (sectionAt G z ≫ f) x ∈ c.U.val
  have hw : sectionAt G z ≫ f = t ≫ sectionAt F z :=
    (actualStableMarkedSection_baseChange_isPullback F t z).w
  rw [hw]
  exact show t x ∈ sectionAt F z ⁻¹ᵁ c.U.val by rw [c.contains]; trivial

theorem after_parameter (b : Chart G z) (hb : b.U.val ≤ f ⁻¹ᵁ c.U.val) :
    ∃ u : Γ((G).prestable.curve,b.U.val)ˣ,
      (f).appLE _ _ hb c.t = b.t * (u : Γ((G).prestable.curve,b.U.val)) := by
  apply associate _ _ b.regular
  have hc := actualAffinePrincipalIdeal_comap_appLE f (sectionAt F z).ker
    c.U.property b.U.property hb c.t c.equation
  have he : (sectionAt G z).ker = (sectionAt F z).ker.comap f :=
    actualStableMarkedIdeal_baseChange F t z
  exact hc.symm.trans ((congrArg (fun I => I.ideal b.U) he.symm).trans b.equation)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
