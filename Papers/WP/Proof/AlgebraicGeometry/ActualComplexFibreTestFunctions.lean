import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayAtlas

/-! All compatible smooth real fields on a plane cover form a space
of test functions. A chart computation may use the fields themselves
without choosing or justifying an independent spanning family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}

namespace Cover

def functions (C : Cover ι) : Submodule ℝ (ι → ℂ → ℝ) where
  carrier := {f | (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ i j z, z ∈ (C.change i j).source →
    f i z = f j (C.change i j z)}
  zero_mem' := ⟨fun _ => contDiff_const, fun _ _ _ _ => rfl⟩
  add_mem' hf hg := ⟨fun i => (hf.1 i).add (hg.1 i), fun i j z hz =>
    congrArg₂ (· + ·) (hf.2 i j z hz) (hg.2 i j z hz)⟩
  smul_mem' c _ hf := ⟨fun i => (contDiff_const (c := c)).smul (hf.1 i), fun i j z hz =>
    congrArg (c • ·) (hf.2 i j z hz)⟩

def tests (C : Cover ι) : Tests C C.functions where
  value := C.functions.subtype
  smooth h := h.2.1
  agree h := h.2.2

end Cover

def Field.asTest (f : Field C) : C.functions :=
  ⟨f.val,f.smooth,f.agree⟩

theorem Field.read (f : Field C) : C.tests.value f.asTest = f.val := rfl

theorem Field.difference (f g : Field C) (i : ι) (z : ℂ) :
    C.tests.eval (f.asTest - g.asTest) (i,z) = f.val i z - g.val i z := rfl

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
