import Papers.WP.Proof.AlgebraicGeometry.ActualConicMarkedRingPoints

/-! Gluing and section equations for algebras over a fixed complex base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeAlgebra
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {R : Type} [CommRing R]
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "X" => (Polynomial.X : P)

open ProjectiveSmoothingSections
local notation "C" => Polynomial.C
local notation "X₀" => (Polynomial.X : Polynomial ℂ)
variable {S : Type} [CommRing S]

variable {A B D H : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing H]
  [Algebra A B] [Algebra A D] [Algebra A H]
local notation "ι" => algebraMap A B
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

def test (f : B →ₐ[A] D) := Spec.map (CommRingCat.ofHom f.toRingHom)

variable (σ : ℂ →+* A)

def parameterPoint (t : A) := Spec.map (CommRingCat.ofHom (atBase σ t))

def centerMap (x y : B) := node (pair ((ι).comp σ) x y)

def infinityMap (b : Bool) (t : A) (p : D) :=
  infinity b (pair ((κ).comp σ) (κ t) p)

theorem base_restrict (t : A) :
    Spec.algebraMap A B ≫ parameterPoint σ t =
      Spec.map (CommRingCat.ofHom (atBase ((ι).comp σ) (ι t))) := by
  rw [Spec.algebraMap, parameterPoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (ι).comp (atBase σ t) = _
  apply Polynomial.ringHom_ext
  · intro r
    change ι (atBase σ t (C r)) = atBase ((ι).comp σ) (ι t) (C r)
    rw [atBase_const, atBase_const]
    rfl
  change ι (atBase σ t X₀) = atBase ((ι).comp σ) (ι t) X₀
  rw [atBase_var, atBase_var]

theorem center_over {t : A} {x y : B} (h : x * y = ι t) :
    centerMap σ x y ≫ Q = Spec.algebraMap A B ≫ parameterPoint σ t := by
  rw [centerMap, node_over _ _ _ _ h, base_restrict]

theorem outer_over (b : Bool) (t : A) (p : D) :
    infinityMap σ b t p ≫ Q = Spec.algebraMap A D ≫ parameterPoint σ t := by
  rw [infinityMap, infinity_over, base_restrict]

private theorem restrict_ground (i : B →ₐ[A] H) : i.toRingHom.comp ((ι).comp σ) =
    (η).comp σ := RingHom.ext (fun r => i.commutes (σ r))

theorem center_pull (i : B →ₐ[A] H) (x y : B) :
    test i ≫ centerMap σ x y = centerMap σ (i x) (i y) := by
  rw [test, centerMap, node_restrict, restrict_ground]
  rfl

theorem outer_pull (b : Bool) (j : D →ₐ[A] H) (t : A) (p : D) :
    test j ≫ infinityMap σ b t p = infinityMap σ b t (j p) := by
  rw [test, infinityMap, infinity_restrict, restrict_ground]
  change infinity b (pair ((η).comp σ) (j (κ t)) (j p)) = _
  rw [AlgHom.commutes]
  rfl

theorem charts_agree_iff (i : B →ₐ[A] H) (j : D →ₐ[A] H)
    (b : Bool) {t : A} {x y : B} (p : D) (h : x * y = ι t) :
    test i ≫ centerMap σ x y = test j ≫ infinityMap σ b t p ↔
      (if b then i y else i x) * j p = 1 := by
  rw [center_pull, outer_pull]
  have hi : i x * i y = η t := by rw [← map_mul, h, AlgHom.commutes]
  exact glue_rule _ _ _ _ _ _ hi

theorem moving_agree_iff (b : Bool) (s : B →ₐ[A] A) (t : A) (x y : B) :
    test s ≫ centerMap σ x y = parameterPoint σ t ≫ movingSection ℂ b ↔
      s x = (if b then 1 else t) ∧ s y = (if b then t else 1) := by
  rw [center_pull, parameterPoint, moving_value]
  change node (pair σ (s x) (s y)) = node _ ↔ _
  rw [node_injective.eq_iff]
  constructor
  · intro he
    exact ⟨by simpa only [pair_x] using DFunLike.congr_fun he (innerX ℂ),
      by simpa only [pair_y] using DFunLike.congr_fun he (outerY ℂ)⟩
  exact fun ⟨h, k⟩ => by rw [h, k]

theorem infinity_agree_iff (b : Bool) (v : D →ₐ[A] A) (t : A) (p : D) :
    test v ≫ infinityMap σ b t p = parameterPoint σ t ≫ infinitySection ℂ b ↔ v p = 0 := by
  rw [outer_pull, parameterPoint, infinity_value]
  change infinity b (pair σ t (v p)) = infinity b _ ↔ _
  rw [(infinity_injective b).eq_iff]
  exact ⟨fun h => by simpa only [pair_y] using DFunLike.congr_fun h (outerY ℂ),
    fun h => by rw [h]⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
