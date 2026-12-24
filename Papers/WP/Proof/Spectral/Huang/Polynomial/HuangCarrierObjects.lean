import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.External.ShortFullFillingGeometry

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v w
namespace WP.V5.Spectral
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry Finset MeasureTheory Set Real

namespace CarrierPattern
abbrev Edge {k : ℕ} (p : CarrierPattern k) := p.Pair ⊕ {i : Fin k // i ∈ p.unpaired}

def edgeOfSlot {k : ℕ} (p : CarrierPattern k) (i : Fin k) : p.Edge :=
  if h : ∃ A : p.Pair, i ∈ A.val then Sum.inl (Classical.choose h)
  else Sum.inr ⟨i, mem_sdiff.mpr ⟨mem_univ _, by
    intro hi
    obtain ⟨A, hA, hiA⟩ := mem_biUnion.mp hi
    exact h ⟨⟨A, hA⟩, hiA⟩⟩⟩

lemma edgeOfSlot_pair {k : ℕ} (p : CarrierPattern k) (A : p.Pair)
    {i : Fin k} (hi : i ∈ A.val) : p.edgeOfSlot i = Sum.inl A := by
  have hex : ∃ B : p.Pair, i ∈ B.val := ⟨A, hi⟩
  have heq : Classical.choose hex = A := by
    apply Subtype.ext
    by_contra hne
    have hd := p.property.2.2.2.1 (Classical.choose hex).val (Classical.choose hex).property
      A.val A.property hne
    exact disjoint_left.mp hd (Classical.choose_spec hex) hi
  simp only [edgeOfSlot, dite_eq_left hex, heq]

lemma edgeOfSlot_unpaired {k : ℕ} (p : CarrierPattern k)
    (i : {i : Fin k // i ∈ p.unpaired}) : p.edgeOfSlot i.val = Sum.inr i := by
  have hnot : ¬ ∃ A : p.Pair, i.val ∈ A.val := by
    rintro ⟨A, hi⟩
    exact (mem_sdiff.mp i.property).2 (mem_biUnion.mpr ⟨A.val, A.property, hi⟩)
  simp only [edgeOfSlot, dite_eq_right hnot]

def slotLengths {k : ℕ} (p : CarrierPattern k) (y : p.Edge → ℝ) : Fin k → ℝ :=
  fun i => y (p.edgeOfSlot i)

lemma slotLengths_paired {k : ℕ} (p : CarrierPattern k) (y : p.Edge → ℝ) :
    PairedLengths p (p.slotLengths y) := by
  intro A hA i hi j hj
  simp only [slotLengths, edgeOfSlot_pair p ⟨A, hA⟩ hi, edgeOfSlot_pair p ⟨A, hA⟩ hj]

lemma slotLengths_positive {k : ℕ} (p : CarrierPattern k) (y : p.Edge → ℝ)
    (hy : ∀ e, 0 < y e) : ∀ i, 0 < p.slotLengths y i := fun _i => hy _

lemma slotLengths_continuous {k : ℕ} (p : CarrierPattern k) :
    Continuous (p.slotLengths : (p.Edge → ℝ) → Fin k → ℝ) :=
  continuous_pi (fun i => continuous_apply (p.edgeOfSlot i))

/-- One integration variable and one Jacobian factor per actual edge,
including one rather than two variables for an internally paired slot. -/
lemma jacobian_slotLengths {k : ℕ} (p : CarrierPattern k) (y : p.Edge → ℝ) :
    p.jacobian (p.slotLengths y) = ∏ e : p.Edge, y e := by
  unfold jacobian
  rw [← prod_coe_sort p.unpaired (p.slotLengths y), Fintype.prod_sum_type]
  congr 1
  · apply prod_congr rfl
    intro A _
    unfold slotLengths pairRepresentative
    rw [edgeOfSlot_pair p A (min'_mem _ _)]
  · apply prod_congr rfl
    intro i _
    exact congrArg y (p.edgeOfSlot_unpaired i)
end CarrierPattern

/-- The actual intrinsic geodesic-boundary model attached to a WP moduli point.
Its primitive classes are genuine primitive deck-axis classes, and its boundary
lengths are the same marked lengths used in G's WP measure. -/
structure HuangBorderedSurface (h a k : ℕ) (x : Fin k → ℝ) where
  model : BorderedGeometry.{u,w}
  boundary : BoundaryRealization model
  genus_eq : model.genus = h
  cusps_eq : model.cusps = a
  boundaryIndex : Fin k ≃ Fin model.boundaries
  length_eq : ∀ i, model.curves.length (boundary.curve (boundaryIndex i)) = x i

structure HuangBorderedModuliFamily {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) where
  realize : ∀ (h a k : ℕ), WP.Stable h (a + k) → ∀ x : Fin k → ℝ,
    (∀ i, 0 < x i) → G.Moduli h (a + k) (carrierBoundaryLengths a x) →
      HuangBorderedSurface.{u,w} h a k x

def huangFillingOrbital {h a k : ℕ} {x : Fin k → ℝ}
    (S : HuangBorderedSurface.{u,w} h a k x) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ γ ∈ (S.model.curves.short T).filter (FullFilling S.model S.boundary),
    ∑ ν ∈ Finset.Icc 1 ⌊T / S.model.curves.length γ⌋₊,
      S.model.curves.length γ * f ((ν : ℝ) * S.model.curves.length γ) /
        sinh ((ν : ℝ) * S.model.curves.length γ / 2)

/-- Huang's actual normalized filling fibre integral, not an arbitrary bounded
function chosen to satisfy a later remainder estimate. -/
def huangCarrierFibre {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (B : HuangBorderedModuliFamily.{u,v,w} G) (h a k : ℕ) (hs : WP.Stable h (a + k))
    (x : Fin k → ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  if hx : ∀ i, 0 < x i then
    (∫ X, huangFillingOrbital (B.realize h a k hs x hx X) f T
      ∂G.wpMeasure h (a + k) (carrierBoundaryLengths a x)) /
        wpVolume G h (a + k) (carrierBoundaryLengths a x)
  else 0

def actualCarrierKernel {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h a : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ q : ComplementaryAllocation p g n h a, p.jacobian x * labeledBoundaryWeight G q x

def huangCarrierIntegral {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (B : HuangBorderedModuliFamily.{u,v,w} G) (g n h a k : ℕ)
    (hs : WP.Stable h (a + k)) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ p : CarrierPattern k,
    ∫ y in {y : p.Edge → ℝ | ∀ e, 0 < y e},
      huangCarrierFibre G B h a k hs (p.slotLengths y) f T *
        actualCarrierKernel G p g n h a (p.slotLengths y)

end WP.V5.Spectral
