import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedPointFrameRatio

/-! Read a complex point transition from two evaluations in a common chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale
local notation "T" => Spec (CommRingCat.of ℂ)

def evaluates {X Y V W : Scheme.{0}} (σ : X ⟶ W)
    (r : unit X ≅ conormal σ) (m : (T) ⟶ Y) (f : Y ⟶ W) (g : (T) ⟶ X)
    (h : m ≫ f = g ≫ σ) (τ : (T) ⟶ V) (z : V ⟶ Y)
    (hz : τ ≫ z = 𝟙 (T) ≫ m) (p : unit (T) ≅ conormal τ) (u : ℂ) : Prop :=
  sectionImage (𝟙 (T)) ((framePullback g r).hom ≫ conormalMap σ m f g h) ≫
    conormalMap m τ z (𝟙 (T)) hz =
  Scalars.multiply (T) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv u) ≫ p.hom

variable {B C V : Scheme.{0}} {g n : ℕ}
    {F : StableMarkedCurveFamily B g n} {G : StableMarkedCurveFamily C g n}
    {s : (T) ⟶ B} {t : (T) ⟶ C}

theorem read_point_evaluates (e : cartesianStableFamily F s ⟶ cartesianStableFamily G t)
    (k : Fin n) (r : unit B ≅ markedCotangent F k) (v : unit C ≅ markedCotangent G k)
    (τ : (T) ⟶ V) (z : V ⟶ (cartesianStableFamily G t).prestable.curve)
    (p : unit (T) ≅ conormal τ) (u : ℂˣ)
    (m : (T) ⟶ (cartesianStableFamily G t).prestable.curve)
    (f : (cartesianStableFamily G t).prestable.curve ⟶ F.prestable.curve)
    (g' : (cartesianStableFamily G t).prestable.curve ⟶ G.prestable.curve)
    (hm : m = (cartesianStableFamily G t).prestable.marks k)
    (h₁ : f = e.iso.inv ≫ pullback.fst F.prestable.projection s)
    (h₂ : g' = pullback.fst G.prestable.projection t)
    (h' : τ ≫ z = 𝟙 (T) ≫ m)
    (hf : m ≫ f = s ≫ F.prestable.marks k)
    (hg : m ≫ g' =
      t ≫ G.prestable.marks k)
    (hr : evaluates (F.prestable.marks k) r m f s hf τ z h' p u.val)
    (hv : evaluates (G.prestable.marks k) v m g' t hg τ z h' p 1) :
    complexPointEval (𝟙 (T)) (markedCotangentTransition e k r v).val = u.val := by
  unfold evaluates at hr hv
  subst m f g'
  rw [transition_induced]
  refine point_ratio _ _ p (conormalMap _ τ z (𝟙 (T)) h') u ?_ ?_
  · rw [induced_action]
    exact hr
  · rw [map_one, Scalars.multiply_one, Category.id_comp] at hv
    exact hv


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
