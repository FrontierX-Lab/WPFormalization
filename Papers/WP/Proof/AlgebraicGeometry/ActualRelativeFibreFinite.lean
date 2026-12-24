import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Detect finiteness of a proper relative map from its original
residue-field maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {X Y S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ q = p)

/-- The induced map on the same original scheme-theoretic base fibre. -/
def actualRelativeFibreMap (s : S) : p.fiber s ⟶ q.fiber s :=
  pullback.lift (p.fiberι s ≫ f) (p.fiberToSpecResidueField s) (by
    rw [Category.assoc, h, p.fiber_fac])

@[reassoc]
theorem actualRelativeFibreMap_ι (s : S) :
    actualRelativeFibreMap f h s ≫ q.fiberι s = p.fiberι s ≫ f :=
  pullback.lift_fst _ _ _

/-- Injectivity of every original fibre map reflects to the total scheme. -/
theorem actualRelativeMap_injective_of_fibres
    (hf : ∀ s : S, Function.Injective (actualRelativeFibreMap f h s)) :
    Function.Injective f := by
  intro x y hxy
  let s := p x
  have hy : p y = s := by
    have hx := congrArg (fun m : X ⟶ S => m x) h
    have hy := congrArg (fun m : X ⟶ S => m y) h
    rw [← hy, Scheme.Hom.comp_apply, ← hxy, ← Scheme.Hom.comp_apply, hx]
  have hx' : x ∈ Set.range (p.fiberι s) := by rw [p.range_fiberι]; exact rfl
  have hy' : y ∈ Set.range (p.fiberι s) := by rw [p.range_fiberι]; exact hy
  obtain ⟨a, ha⟩ := hx'
  obtain ⟨b, hb⟩ := hy'
  have ha' : q.fiberι s (actualRelativeFibreMap f h s a) = f x := by
    rw [← Scheme.Hom.comp_apply, actualRelativeFibreMap_ι, Scheme.Hom.comp_apply, ha]
  have hb' : q.fiberι s (actualRelativeFibreMap f h s b) = f y := by
    rw [← Scheme.Hom.comp_apply, actualRelativeFibreMap_ι, Scheme.Hom.comp_apply, hb]
  have hab : a = b := hf s ((q.fiberι s).isEmbedding.injective (ha'.trans (hxy.trans hb'.symm)))
  exact ha.symm.trans ((congrArg (p.fiberι s) hab).trans hb)

/-- Surjectivity of every original fibre map reflects to the total scheme. -/
theorem actualRelativeMap_surjective_of_fibres
    (hf : ∀ s : S, Function.Surjective (actualRelativeFibreMap f h s)) :
    Function.Surjective f := by
  intro y
  let s := q y
  have hy : y ∈ Set.range (q.fiberι s) := by rw [q.range_fiberι]; exact rfl
  obtain ⟨b, hb⟩ := hy
  obtain ⟨a, ha⟩ := hf s b
  have hι : q.fiberι s (actualRelativeFibreMap f h s a) = f (p.fiberι s a) := by
    rw [← Scheme.Hom.comp_apply, actualRelativeFibreMap_ι, Scheme.Hom.comp_apply]
  exact ⟨p.fiberι s a, hι.symm.trans ((congrArg (q.fiberι s) ha).trans hb)⟩

/-- A map between the original relative schemes is finite when the
source is proper, the target is separated, and their residue fibres
are identified by the actual relative map. -/
theorem actualRelativeMap_isFinite_of_fibreIsos [IsProper p] [IsSeparated q]
    (hf : ∀ s : S, IsIso (actualRelativeFibreMap f h s)) : IsFinite f := by
  let : IsProper (f ≫ q) := h.symm ▸ inferInstanceAs (IsProper p)
  let : IsProper f := IsProper.of_comp f q
  have hinj := actualRelativeMap_injective_of_fibres f h fun s => by
    let := hf s
    exact (actualRelativeFibreMap f h s).homeomorph.injective
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_injective hinj
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WP.AlgebraicGeometry
