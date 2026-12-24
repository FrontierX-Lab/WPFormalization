import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlackPortDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.RootMarks

/-! Genuine vertex/corner blob-star seeds. The root is a finite actual blob
patch with its interior-vertex/corner/area mark. Its K black ports carry
ordinary pi/2 descendants; precisely one is infinite in the infinite seed.
No whole star is identified with the old leaf-rooted P_0-infinity source. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common Common.Followup

instance (p : PatchShape) : MeasurableSpace (BlackPort p) := ⊤
instance (p : PatchShape) : MeasurableSingletonClass (BlackPort p) := ⟨fun _ => trivial⟩

abbrev OtherPort (p : PatchShape) (I : BlackPort p) := {j : BlackPort p // j ≠ I}
instance otherPort_fintype (p : PatchShape) (I : BlackPort p) : Fintype (OtherPort p I) :=
  Fintype.ofFinite _
abbrev FiniteChildren (p : PatchShape) := BlackPort p → FiniteTree
abbrev OtherChildren (p : PatchShape) (I : BlackPort p) := OtherPort p I → FiniteTree

abbrev FiniteForestSeed := Σ p : PatchShape,
  (Coordinates p.shape × PatchRootMark p) × FiniteChildren p
abbrev CompleteDecoration := Σ p : PatchShape,
  (Coordinates p.shape × PatchRootMark p) × (Σ I : BlackPort p, OtherChildren p I)
abbrev InfiniteStarSeed := Σ p : PatchShape,
  (Coordinates p.shape × PatchRootMark p) ×
    (Σ I : BlackPort p, OtherChildren p I × Spine (Real.pi/2))

def halfType : SpineType := ⟨Real.pi/2, by constructor <;> linarith [Real.pi_pos]⟩
def ordinaryChildLaw : Measure FiniteTree := criticalTreeMeasure (Real.pi/2)
def ordinaryLeafMass (m : ℕ) : ℝ≥0∞ := ordinaryChildLaw {t | t.1.numLeaves = m}

theorem ordinaryLeafMass_zero : ordinaryLeafMass 0 = 0 := by
  have he : {t : FiniteTree | t.1.numLeaves = 0} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact Nat.ne_of_gt t.1.numLeaves_pos
  rw [ordinaryLeafMass, he, measure_empty]

def forestLeafCount (d : FiniteForestSeed) : ℕ :=
  redBit d.1 + ∑ j : BlackPort d.1, (d.2.2 j).1.numLeaves

/-- This counts ALL original red leaves. It is the n of v5's root
normalizer, while the old whole leaf-rooted coefficient index was N=n−1. -/
def completeSideMass (d : CompleteDecoration) : ℕ :=
  redBit d.1 + ∑ j : OtherPort d.1 d.2.2.1, (d.2.2.2 j).1.numLeaves

def uniformBlackPort (p : PatchShape) : Measure (BlackPort p) :=
  (blackPorts p : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformBlackPort_probability (p : PatchShape) : IsProbabilityMeasure (uniformBlackPort p) := by
  constructor
  rw [uniformBlackPort, Measure.smul_apply, Measure.count_univ]
  simp only [ENat.card_eq_coe_natCard, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt (blackPorts_pos p)))
    (ENNReal.natCast_ne_top _)

def attachOrdinaryChildren (d : RootDecoration) : Measure FiniteForestSeed :=
  (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).map
    (fun children => ⟨d.1,(d.2,children)⟩)

def finiteForestLaw : Measure FiniteForestSeed := rootDecorationQ.bind attachOrdinaryChildren

def rootNormalizer (n : ℕ) : ℝ≥0∞ := finiteForestLaw {d | forestLeafCount d = n}

def finiteConditionedForestLaw (n : ℕ) : Measure FiniteForestSeed :=
  (rootNormalizer n)⁻¹ • finiteForestLaw.restrict {d | forestLeafCount d = n}

def attachCompleteDecoration (d : RootDecoration) : Measure CompleteDecoration :=
  (uniformBlackPort d.1).bind (fun I =>
    (Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).map
      (fun others => ⟨d.1,(d.2,⟨I,others⟩)⟩))

def infiniteCompleteDecorationLaw : Measure CompleteDecoration :=
  sizeBiasedRootQ.bind attachCompleteDecoration

open Classical in
/-- Literal proposed density on the complete actual root decoration. Its
RN equality, local-convolution normalizer asymptotic and TV conclusion are
separate proof obligations, not fields of any classical Source. -/
def rootLikelihood (n : ℕ) (d : CompleteDecoration) : ℝ≥0∞ :=
  if n - completeSideMass d > n/2 then
    expectedChildren * ordinaryLeafMass (n - completeSideMass d) / rootNormalizer n
  else 0

def attachInfiniteStar (S : ClassicalSpineSource halfType) (d : RootDecoration) :
    Measure InfiniteStarSeed :=
  (uniformBlackPort d.1).bind (fun I =>
    ((Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).prod S.probability).map
      (fun q => ⟨d.1,(d.2,⟨I,q⟩)⟩))

def infiniteStarLaw (S : ClassicalSpineSource halfType) : Measure InfiniteStarSeed :=
  sizeBiasedRootQ.bind (attachInfiniteStar S)

/-- Forget only the initial type proof to draw this pi/2 child in the
frozen triangle carrier. Its distribution remains pi/2, not P_0-infinity.
The artificial incoming root is to be removed in the actual black-port graft. -/
def halfSpineGeometry (w : Spine (Real.pi/2)) : Spine 0 :=
  ⟨w.val, by
    intro k
    cases k with
    | zero =>
      have h := w.property 0
      refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
      change 0 < finiteType (w.val 0) + continuationType (w.val 0)
      exact add_pos h.1 h.2.1
    | succ k => exact w.property (k+1)⟩

def finiteChildCode (t : FiniteTree) : Code := .inl t
def infiniteChildCode (w : Spine (Real.pi/2)) : Code := .inr (halfSpineGeometry w)

end WP.V5.Brownian.BC.VertexRoot
