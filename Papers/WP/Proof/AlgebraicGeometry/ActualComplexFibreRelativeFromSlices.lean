import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeEntry

/-! Pointwise Green energies of actual finite divisors produce the local
presentation used by the projection theorem. The test space of sections and
the auxiliary divisor are allowed to vary from fibre to fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open _root_.AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {d g n u v : ℕ} {x : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f : Field C) (A : Curvature C) (r : Field C)

local notation "ground" => Spec (CommRingCat.of ℂ)

inductive OnSlice (y : Model d) {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} (p : Data X u v) : ℝ → ℂ → Prop
  | of_disks {K : Plane.Cover ι} {V : Type} [AddCommGroup V] [Module ℝ V]
      (T : Plane.Tests K V) (s t : V) {l j : ℕ} {D : Cut F 3 l} {E : Cut F 2 j}
      (h : p.Allowed D E)
      (hw : ∀ i, K.weight i i = restrict y (C.weight i i))
      (hn : ∀ i z, 0 ≤ K.weight i i z)
      (hf : ∀ i, T.value t i = restrict y (f.val i))
      (hg : ∀ i, T.value s i = restrict y (r.val i)) :
      OnSlice y p ((T.energy (A.continuous y)).potential h s t) (Moving.incoming h : ℂ)

variable {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} {p : Data X u v} {y : Model d} {a : ℝ} {b : ℂ}

theorem OnSlice.value (h : OnSlice f A r y p a b) :
    C.height f A r complex_square y = a + Real.log (Complex.normSq b) ∧ b ≠ 0 := by
  cases h with
  | of_disks T s t h hw hn hf hg =>
    rw [height_eq f A r complex_square T s t y hw hn hf hg,
      Energy.potential, logSq, sub_add_cancel]
    exact ⟨rfl, (Moving.incoming h).ne_zero⟩

variable {κ : Type} {Y : κ → Family g n} {P : Pieces Y d}
    {k : DetFrames P} {B : Charts k u v} (T : Potentials B) {i : Index Y}

def from_slices (hs : C.Separate f A r) (c : Model d → ℂ) (hc : AnalyticAt ℂ c x)
    (he : ∀ᶠ z in 𝓝 x, ∃ hz, OnSlice f A r z (B.data i z hz) (T.value i z) (c z)) :
    Symbol (T.value i) x where
  Index := ι
  finite := inferInstance
  cover := C
  first := f
  second := r
  curvature := A
  separate := hs
  incoming := c
  analytic := hc
  nonzero := by
    obtain ⟨_, h⟩ := he.self_of_nhds
    exact (h.value f A r).2
  energy := by
    filter_upwards [he] with z hz
    obtain ⟨_, h⟩ := hz
    exact (h.value f A r).1

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
