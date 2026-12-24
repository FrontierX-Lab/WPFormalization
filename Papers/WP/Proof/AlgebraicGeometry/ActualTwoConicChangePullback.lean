import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicChange

/-! Compatibility of the actual five-point conic model with affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

/-- A matching condition on two Cartesian factors gives a Cartesian product,
provided the condition is reflected by the comparison on the factors. -/
theorem pair_pullback {X Y Z B J X' Y' Z' B' J' : Scheme.{0}}
    {u : Z ⟶ X} {v : Z ⟶ Y} {n : X ⟶ J} {f : Y ⟶ J}
    {u' : Z' ⟶ X'} {v' : Z' ⟶ Y'} {n' : X' ⟶ J'} {f' : Y' ⟶ J'}
    {k : X' ⟶ X} {l : Y' ⟶ Y} {s : B' ⟶ B} {p : X ⟶ B} {q : Y ⟶ B}
    {p' : X' ⟶ B'} {q' : Y' ⟶ B'} {g : Z' ⟶ Z} {r : Z ⟶ B} {r' : Z' ⟶ B'}
    (H : IsPullback u v n f) (H' : IsPullback u' v' n' f')
    (K : IsPullback k p' p s) (L : IsPullback l q' q s)
    (hu : u ≫ p = r) (hv : v ≫ q = r) (hu' : u' ≫ p' = r') (hv' : v' ≫ q' = r')
    (gu : g ≫ u = u' ≫ k) (gv : g ≫ v = v' ≫ l) (hg : g ≫ r = r' ≫ s)
    (reflects : ∀ {D : Scheme.{0}} (x : D ⟶ X') (z : D ⟶ Y'),
      x ≫ p' = z ≫ q' → (x ≫ k) ≫ n = (z ≫ l) ≫ f → x ≫ n' = z ≫ f') :
    IsPullback g r' r s := by
  apply IsPullback.mk' hg
  · intro D a b ha hb
    apply H'.hom_ext
    · apply K.hom_ext
      · rw [Category.assoc, Category.assoc, ← gu, ← Category.assoc, ← Category.assoc, ha]
      rw [Category.assoc, Category.assoc, hu', hb]
    apply L.hom_ext
    · rw [Category.assoc, Category.assoc, ← gv, ← Category.assoc, ← Category.assoc, ha]
    rw [Category.assoc, Category.assoc, hv', hb]
  intro D a b h
  have h₁ : (a ≫ u) ≫ p = b ≫ s := by rw [Category.assoc, hu, h]
  have h₂ : (a ≫ v) ≫ q = b ≫ s := by rw [Category.assoc, hv, h]
  let x := K.lift _ _ h₁
  let z := L.lift _ _ h₂
  have hx : x ≫ k = a ≫ u := K.lift_fst _ _ _
  have hz : z ≫ l = a ≫ v := L.lift_fst _ _ _
  have hx' : x ≫ p' = b := K.lift_snd _ _ _
  have hz' : z ≫ q' = b := L.lift_snd _ _ _
  have hw : x ≫ n' = z ≫ f' := reflects x z (hx'.trans hz'.symm)
    (by rw [hx, hz, Category.assoc, Category.assoc, H.w])
  refine ⟨H'.lift x z hw, H.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, gu, H'.lift_fst_assoc, hx]
  · rw [Category.assoc, gv, H'.lift_snd_assoc, hz]
  rw [← hu', H'.lift_fst_assoc, hx']

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

variable (S : Type) [CommRing S] (φ : R →+* S)
    (σ : Polynomial K →+* S) (e : φ.comp ρ = σ)
local notation "Y₁" => BaseChange.Fibre K S σ
local notation "p₁" => BaseChange.structureMorphism K S σ
local notation "q₁" => BaseChange.quotientChart K S σ
local notation "W₁" => BaseChange.polynomialChart K S σ
local notation "H₁" => RelativeP1.polynomialChart K S σ
local notation "L₁" => RelativeP1.Line K S σ
local notation "s" => Spec.map (CommRingCat.ofHom φ)

local notation "κ" => conicChange K R ρ S φ σ e

variable (δ : Polynomial K →+* S) (d : φ.comp τ = δ)
    (h₁ : RelativeP1.coefficientMap K S δ = RelativeP1.coefficientMap K S σ)

local notation "λ₁" => conicChange K R τ S φ δ d
local notation "u₁" => left K S σ δ h₁
local notation "v₁" => right K S σ δ h₁
local notation "proj₁" => projection K S σ δ h₁
local notation "N₁" => near K S σ
local notation "F₁" => far K S σ δ h₁
local notation "Π₁" => total K S σ δ h₁
local notation "Π₀" => total K R ρ τ h

local notation "γ" => totalChange K R ρ τ h S φ σ e δ d h₁

theorem totalChange_square : IsPullback (γ) (proj₁) (proj) (s) :=
  pair_pullback (IsPullback.of_hasPullback (N) (F)) (IsPullback.of_hasPullback (N₁) (F₁))
    (conicChange_square K R ρ S φ σ e) (conicChange_square K R τ S φ δ d)
    rfl (projection_right K R ρ τ h).symm rfl (projection_right K S σ δ h₁).symm
    (totalChange_left K R ρ τ h S φ σ e δ d h₁) (totalChange_right K R ρ τ h S φ σ e δ d h₁)
    (totalChange_base K R ρ τ h S φ σ e δ d h₁)
    (fun x z hc => (match_change K R ρ τ h S φ σ e δ d h₁ x z hc).mpr)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
