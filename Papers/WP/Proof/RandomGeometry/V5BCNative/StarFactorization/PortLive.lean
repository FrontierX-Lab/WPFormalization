import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.PortDisintegration

/-! The previous product disintegration is now applied to the SAME actual
finite child array. This identifies the restricted port-live pushforward,
not a separately chosen or arbitrary probability model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

def portEvent (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) : Set (FiniteChildren d.1) :=
  {c | forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧ n/2 < (c I).1.numLeaves}

theorem measurableSet_portEvent (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    MeasurableSet (portEvent n d I) := by
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  exact ((measurableSet_forestSize n).preimage hm).inter
    (measurableSet_lt measurable_const (measurable_nonrootLeaves.comp (measurable_pi_apply I)))

def portLiveMeasure (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) : Measure CompleteDecoration :=
  ((Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).restrict (portEvent n d I)).map
    (fun c => completeForPort d.1 I (d.2,c))

theorem measurable_completeForPortChildren (d : RootDecoration) (I : BlackPort d.1) :
    Measurable (fun c : FiniteChildren d.1 => completeForPort d.1 I (d.2,c)) :=
  (measurable_completeForPort d.1 I).comp (measurable_const.prodMk measurable_id)

theorem splitPortEvent_preimage (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    (childrenSplit d.1 I) ⁻¹' splitPortEvent n d I = portEvent n d I := by
  ext c
  have h := forestLeafCount_split (⟨d.1,(d.2,c)⟩ : FiniteForestSeed) I
  change ((c I).1.numLeaves + completeSideMass (completeForPort d.1 I (d.2,c)) = n ∧
    n/2 < (c I).1.numLeaves) ↔
    (forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧ n/2 < (c I).1.numLeaves)
  rw [h]

theorem portLiveMeasure_eq_split (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    portLiveMeasure n d I = splitPortLiveMeasure n d I := by
  have hp : Measurable (fun q : FiniteTree × OtherChildren d.1 I => otherDecoration d I q.2) :=
    (measurable_otherDecoration d I).comp measurable_snd
  rw [splitPortLiveMeasure,← (childrenSplit_measurePreserving d.1 I).map_eq,
    Measure.restrict_map (childrenSplit d.1 I).measurable (measurableSet_splitPortEvent n d I),
    Measure.map_map hp (childrenSplit d.1 I).measurable,splitPortEvent_preimage]
  rfl

theorem portLiveMeasure_eq_density (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    portLiveMeasure n d I = (completeAtPort d I).withDensity (sideLikelihood n) := by
  rw [portLiveMeasure_eq_split,splitPortLiveMeasure_eq]

end WP.V5.Brownian.BC.StarFactor
