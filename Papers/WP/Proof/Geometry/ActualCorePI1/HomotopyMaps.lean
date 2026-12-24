import Papers.WP.Proof.Geometry.ActualCorePI1.Naturality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.CorePI1
open CategoryTheory

/-- The π₁ map of a genuine homeomorphism is bijective, on the ACTUAL
induced map. This reuses Mathlib's homotopy-equivalence functor. -/
theorem pi1_map_homeomorph_bijective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  exact E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)

/-- Surjectivity of an ACTUAL induced π₁ map transports along a genuine
path in its source. No basepoint-dependent surjectivity field is added. -/
theorem pi1_map_surjective_of_path {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x y : X}
    (p : Path x y) (h : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  let F := FundamentalGroupoid.map f
  let e : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm ⟦p⟧
  intro a
  obtain ⟨b, hb⟩ := h ((F.mapIso e).conj.symm a)
  change F.map b = (F.mapIso e).conj.symm a at hb
  refine ⟨e.conj b, ?_⟩
  change F.map (e.conj b) = a
  rw [F.map_conj, hb, MulEquiv.apply_symm_apply]

/-- In a path-connected source, one proved basepoint suffices for the
literal all-basepoints π₁-surjection required by the carrier record. -/
theorem pi1_map_surjective_all_basepoints {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (f : C(X, Y)) (x : X) (h : Function.Surjective (FundamentalGroup.map f x)) :
    ∀ y : X, Function.Surjective (FundamentalGroup.map f y) :=
  fun y => pi1_map_surjective_of_path f (PathConnectedSpace.somePath x y) h

/-- Exact functoriality for the literal induced based-group maps. -/
theorem pi1_map_comp {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext a
  exact Path.Homotopic.Quotient.map_comp

/-- A proved basepoint equality only conjugates by the corresponding
identity isomorphism; it does not change actual π₁-surjectivity. -/
theorem pi1_mapOfEq_surjective_iff {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y}
    (h : f x = y) :
    Function.Surjective (FundamentalGroup.mapOfEq f h) ↔
      Function.Surjective (FundamentalGroup.map f x) := by
  let e := (eqToIso (congrArg FundamentalGroupoid.mk h)).conj
  change Function.Surjective (e.toMonoidHom.comp (FundamentalGroup.map f x)) ↔ _
  constructor
  · intro hs b
    obtain ⟨a, ha⟩ := hs (e b)
    exact ⟨a, e.injective ha⟩
  · intro hs b
    obtain ⟨c, hc⟩ := e.surjective b
    obtain ⟨a, ha⟩ := hs c
    exact ⟨a, by change e (FundamentalGroup.map f x a) = b; rw [ha, hc]⟩

/-- Surjectivity into a model follows once its actual embedding on π₁
is injective and the ACTUAL composed map is proved surjective. -/
theorem pi1_map_surjective_of_comp {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (hg : Function.Injective (FundamentalGroup.map g (f x)))
    (hs : Function.Surjective (FundamentalGroup.map (g.comp f) x)) :
    Function.Surjective (FundamentalGroup.map f x) := by
  intro b
  obtain ⟨a, ha⟩ := hs (FundamentalGroup.map g (f x) b)
  refine ⟨a, hg ?_⟩
  rw [pi1_map_comp] at ha
  exact ha

/-- Exact based functoriality when the first map's basepoint is identified
by a proved equality. The equality transports only the actual basepoint. -/
theorem pi1_mapOfEq_comp {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} (h : f x = y) :
    FundamentalGroup.mapOfEq (g.comp f) (congrArg g h) =
      (FundamentalGroup.map g y).comp (FundamentalGroup.mapOfEq f h) := by
  ext a
  change FundamentalGroup.mapOfEq (g.comp f) (congrArg g h) a =
    FundamentalGroup.map g y (FundamentalGroup.mapOfEq f h a)
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map a (g.comp f)).cast (congrArg g h).symm (congrArg g h).symm =
    Path.Homotopic.Quotient.map ((Path.Homotopic.Quotient.map a f).cast h.symm h.symm) g
  rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp]

end WP.V5.Stage1.CorePI1
