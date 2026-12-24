import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechSectionExact
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopNodal

/-! Section exactness on finite intersections gives the short complex used for a single node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {Y : Scheme.{0}} {n : ℕ}
    {F G H : TopCat.Sheaf (ModuleCat K) Y} (u : F ⟶ G) (v : G ⟶ H)

abbrev Tuple (n r : ℕ) := {s : Fin (r + 1) → Fin n // StrictMono s}
abbrev sectionOpen (U : Fin n → Y.Opens) {r : ℕ} (s : Tuple n r) := ⨅ i, U (s.val i)

def sectionExact (A : Y.Opens) : Prop :=
  Function.Injective (u.hom.app (op A)) ∧
    Function.Exact (u.hom.app (op A)) (v.hom.app (op A)) ∧
    Function.Surjective (v.hom.app (op A))

variable (U : Fin n → Y.Opens) (h : ∀ r (s : Tuple n r), sectionExact u v (sectionOpen U s))

include h in
theorem ordered_zero : actualOrderedCechHom U u ≫ actualOrderedCechHom U v = 0 := by
  apply HomologicalComplex.hom_ext
  intro r
  apply ConcreteCategory.hom_ext
  intro x
  funext s
  exact ((h r s).2.1 _).mpr ⟨x s,rfl⟩

def ordered (h : ∀ r (s : Tuple n r), sectionExact u v (sectionOpen U s)) :
    ShortComplex (CochainComplex (ModuleCat K) ℕ) :=
  ShortComplex.mk (actualOrderedCechHom U u) (actualOrderedCechHom U v) (ordered_zero u v U h)

theorem ordered_exact : (ordered u v U h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro r
  let f := (actualOrderedCechHom U u).f r
  let g := (actualOrderedCechHom U v).f r
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact f g
    intro x
    constructor
    · intro hx
      have he (s : Tuple n r) : v.hom.app (op (sectionOpen U s)) (x s) = 0 :=
        congrFun hx s
      exact ⟨fun s => (((h r s).2.1 _).mp (he s)).choose,
        funext fun s => (((h r s).2.1 _).mp (he s)).choose_spec⟩
    rintro ⟨y,rfl⟩
    exact funext fun s => ((h r s).2.1 _).mpr ⟨y s,rfl⟩
  · change Function.Injective f
    intro x y he
    exact funext fun s => (h r s).1 (congrFun he s)
  change Function.Surjective g
  intro x
  exact ⟨fun s => ((h r s).2.2 (x s)).choose,
    funext fun s => ((h r s).2.2 (x s)).choose_spec⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
