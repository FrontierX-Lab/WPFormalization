import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyMap
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbySupport

/-! Read both relative fields on the largest domain carrying inverse analytic changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Relative.Nearby

variable {d : ℕ} {x y : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f g : Field C) (i j : ι)
local notation "F" i:max j:max => Change.F (C.change i j)

def reads (p : Model d × ℂ) : Prop :=
  C.weight i j p = C.weight j j ((F i j) p) ∧
  C.weight i i p = C.weight j i ((F i j) p) ∧
  f.val i p = f.val j ((F i j) p) ∧ g.val i p = g.val j ((F i j) p)

def changes (y : Model d) :=
  arrow (F i j) (F j i) (reads f g i j) (reads f g j i) y

def Reversible (C : Cover ι (Hermitian.J d) x) : Prop :=
  ∀ i j z, z ∈ (C.change i j).coord.source →
    AnalyticAt ℂ (C.change i j).F (x, z) ∧
    ((C.change j i).F ∘ (C.change i j).F) =ᶠ[𝓝 (x, z)] id ∧
    C.weight i j =ᶠ[𝓝 (x, z)] C.weight j j ∘ (C.change i j).F ∧
    ((C.change i j).F (x, z)).2 ∈ (C.change j i).coord.source

theorem valid_at (h : Reversible C) {z : ℂ} (hz : z ∈ (C.change i j).coord.source) :
    valid (F i j) (F j i) (reads f g i j) (x, z) := by
  obtain ⟨ha,hi,hw,_⟩ := h i j z hz
  filter_upwards [ha.eventually_analyticAt, hi, hw, (C.move i j z hz).2,
    f.agree i j z hz,g.agree i j z hz] with p hp he h₁ h₂ hf hg
  exact ⟨hp,(C.change i j).fst _,he,h₁,h₂,hf,hg⟩

theorem left_near (h : Reversible C) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ tsupport (restrict y (C.weight i i)),
      z ∈ tsupport (restrict y (C.weight i j)) → z ∈ (changes f g i j y).source := by
  apply on_overlap (P := fun p => p.2 ∈ (changes f g i j p.1).source) (C.compact i)
  intro z hz hw
  have hc := C.left i j z hz hw
  obtain ⟨ha, _, _, hl⟩ := h i j z hc
  have ht := valid_at f g i j h hc
  have hu : valid (F j i) (F i j) (reads f g j i) ((F i j) (x, z)) := by
    rw [← to_slice _ _ _ _ ht]
    exact valid_at f g j i h hl
  filter_upwards [eventually_eventually_nhds.mpr ht,
    ha.continuousAt.eventually (eventually_eventually_nhds.mpr hu)] with p hp hq
  exact ⟨hp,hq⟩

end FibreIntegral.Relative.Nearby

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
