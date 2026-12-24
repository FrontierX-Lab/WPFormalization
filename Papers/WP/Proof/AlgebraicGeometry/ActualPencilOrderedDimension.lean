import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStableMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTangentDimensionTest

/-! Relative dimensions at rational points of ordered products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark


variable {f : S ⟶ T} {a : K ⟶ S} {d e : ℕ}

/-- Existence of a smooth open of a specified relative dimension at a complex point. -/
def AtDim (f : S ⟶ T) (a : K ⟶ S) (d : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (j : X ⟶ S) (v : K ⟶ X), v ≫ j = a ∧
    IsOpenImmersion j ∧ SmoothOfRelativeDimension d (j ≫ f)

namespace AtDim

theorem of_smooth (a : K ⟶ S) [h : SmoothOfRelativeDimension d f] : AtDim f a d :=
  ⟨S, 𝟙 _, a, Category.comp_id _, inferInstance, by rw [Category.id_comp]; exact h⟩

theorem etale (f : S ⟶ T) (a : K ⟶ S) [h : Etale f] : AtDim f a 0 := by
  have := (Etale.iff_smoothOfRelativeDimension_zero _).mp h
  exact of_smooth a

theorem comp {k : T ⟶ U} (h : AtDim f a d) (h' : AtDim k (a ≫ f) e) :
    AtDim (f ≫ k) a (d + e) := by
  obtain ⟨X, j, x, hj, ho, hs⟩ := h
  obtain ⟨Y, l, y, hl, hl', ht⟩ := h'
  let z := pullback.lift x y (show x ≫ j ≫ f = y ≫ l by rw [← Category.assoc, hj, hl])
  let b := pullback.fst (j ≫ f) l
  let c := pullback.snd (j ≫ f) l
  have hx : z ≫ b = x := pullback.lift_fst _ _ _
  have hc : SmoothOfRelativeDimension d c := MorphismProperty.pullback_snd _ _ hs
  have he : b ≫ j ≫ f = c ≫ l := pullback.condition
  refine ⟨_, b ≫ j, z, by rw [← Category.assoc, hx, hj], inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc j, ← Category.assoc, he, Category.assoc]
  infer_instance

theorem baseChange {l : U ⟶ T} {j : V ⟶ S} {k : V ⟶ U}
    (sq : IsPullback j k f l) (b : K ⟶ V) (h : AtDim f (b ≫ j) d) :
    AtDim k b d := by
  obtain ⟨X, i, x, hi, ho, hs⟩ := h
  let v := pullback.lift x b hi
  exact ⟨_, pullback.snd i j, v, pullback.lift_snd _ _ _, inferInstance,
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback i j).paste_vert sq) hs⟩

open PencilGrad

theorem ordered [IsProper f] [Flat f] (n : ℕ)
    (b : K ⟶ (OrderedProduct.build f n).base)
    (h : ∀ i, AtDim f (b ≫ (OrderedProduct.build f n).point i) 1) :
    AtDim (OrderedProduct.build f n).down b n := by
  induction n with
  | zero => exact etale (𝟙 T) b
  | succ n ih =>
    let D := OrderedProduct.build f n
    have h₀ : AtDim f (b ≫ pullback.fst f D.down) 1 := h 0
    have h₁ := baseChange (IsPullback.of_hasPullback f D.down) b h₀
    have h₂ : AtDim D.down (b ≫ pullback.snd f D.down) n := by
      apply ih
      intro i
      rw [Category.assoc]
      exact h i.succ
    have hd := h₁.comp h₂
    rw [add_comm] at hd
    exact hd

end AtDim


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
