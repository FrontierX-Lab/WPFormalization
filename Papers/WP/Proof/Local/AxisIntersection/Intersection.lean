import Papers.WP.Proof.Local.AxisIntersection.Minimum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AxisIntersection
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier

/-- Projection of a closed relation along an ACTUAL compact subset is closed.
The compact restriction is essential; no arbitrary analytic projection is
silently called Borel. -/
theorem isClosed_exists_mem_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (S : Set (X × Y)) (hS : IsClosed S)
    (K : Set Y) (hK : IsCompact K) :
    IsClosed {x : X | ∃ y ∈ K, (x,y) ∈ S} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hT : IsClosed {p : X × K | (p.1,(p.2 : Y)) ∈ S} :=
    hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : Prod.fst '' {p : X × K | (p.1,(p.2 : Y)) ∈ S} =
      {x : X | ∃ y ∈ K, (x,y) ∈ S} := by
    ext x
    constructor
    · rintro ⟨⟨a,y⟩,hy,rfl⟩
      exact ⟨y.val,y.property,hy⟩
    · rintro ⟨y,hy,hxy⟩
      exact ⟨(x,⟨y,hy⟩),hxy,rfl⟩
  rw [←he]
  exact isClosedMap_fst_of_compactSpace _ hT

/-- Intersection of the two literal minimum loci within a fixed compact
window is a closed condition on the actual pair of PSL elements. -/
theorem isClosed_axisIntersection_in_compact (K : Set ℍ) (hK : IsCompact K) :
    IsClosed {p : PSL2 × PSL2 | ∃ z ∈ K, z ∈ axisSet p.1 ∩ axisSet p.2} := by
  apply isClosed_exists_mem_compact
    {p : (PSL2 × PSL2) × ℍ | p.2 ∈ axisSet p.1.1 ∩ axisSet p.1.2} _ K hK
  exact (isClosed_axisSet_graph.preimage
    ((continuous_fst.fst).prodMk continuous_snd)).inter
    (isClosed_axisSet_graph.preimage ((continuous_fst.snd).prodMk continuous_snd))

/-- The unrestricted ACTUAL axis-intersection condition is Borel, by compact
exhaustion of H². The source axes need not be selected measurably. -/
theorem measurableSet_axisIntersection :
    MeasurableSet {p : PSL2 × PSL2 | (axisSet p.1 ∩ axisSet p.2).Nonempty} := by
  have he : {p : PSL2 × PSL2 | (axisSet p.1 ∩ axisSet p.2).Nonempty} =
      ⋃ n : ℕ, {p : PSL2 × PSL2 | ∃ z ∈ compactCovering ℍ n,
        z ∈ axisSet p.1 ∩ axisSet p.2} := by
    ext p
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨n,hn⟩ := exists_mem_compactCovering z
      exact mem_iUnion.mpr ⟨n,z,hn,hz⟩
    · rintro hp
      obtain ⟨n,z,_hn,hz⟩ := mem_iUnion.mp hp
      exact ⟨z,hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_axisIntersection_in_compact (compactCovering ℍ n)
      (isCompact_compactCovering ℍ n)).measurableSet

/-- Pullback along actual measurable PSL elements, with no geometric event
or full-support assertion supplied as an interface field. -/
theorem measurableSet_axisIntersection_of_measurable {S : Type*} [MeasurableSpace S]
    (a b : S → PSL2) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {s | (axisSet (a s) ∩ axisSet (b s)).Nonempty} := by
  change MeasurableSet ((fun s => (a s,b s)) ⁻¹'
    {p : PSL2 × PSL2 | (axisSet p.1 ∩ axisSet p.2).Nonempty})
  exact measurableSet_axisIntersection.preimage (ha.prodMk hb)

end WP.V5.Local.AxisIntersection
