import Papers.WP.Proof.RandomGeometry.V5BCNative.Convolution.Step

/-! Exact bridge from the same actual native black-port array/root normalizer
to the scalar convolution that was DEFINED as the real finite child Pi law.
No abstract recursion, probability model or normalizer limit field is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope

def portEnumeration (p : PatchShape) : Fin (blackPorts p) ≃ BlackPort p :=
  (Fintype.equivFinOfCardEq (by simp [blackPorts,Nat.card_eq_fintype_card])).symm

def portReindex (p : PatchShape) : (Fin (blackPorts p) → FiniteTree) ≃ᵐ FiniteChildren p :=
  MeasurableEquiv.piCongrLeft (fun _ : BlackPort p => FiniteTree) (portEnumeration p)

theorem portReindex_measurePreserving (p : PatchShape) :
    MeasurePreserving (portReindex p)
      (Measure.pi (fun _ : Fin (blackPorts p) => ordinaryChildLaw))
      (Measure.pi (fun _ : BlackPort p => ordinaryChildLaw)) :=
  measurePreserving_piCongrLeft (fun _ : BlackPort p => ordinaryChildLaw) (portEnumeration p)

theorem portReindex_count (p : PatchShape) (c : Fin (blackPorts p) → FiniteTree) :
    (∑ j : BlackPort p, (portReindex p c j).1.numLeaves) = arrayLeafCount (blackPorts p) c := by
  have hr (i : Fin (blackPorts p)) : portReindex p c (portEnumeration p i) = c i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : BlackPort p => FiniteTree) (portEnumeration p) c i
  have hs := (portEnumeration p).sum_comp (fun j => (portReindex p c j).1.numLeaves)
  simpa only [hr,arrayLeafCount] using hs.symm

theorem root_array_size_eq_convolution (n : ℕ) (d : RootDecoration) (hn : redBit d.1 ≤ n) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n} =
      convolutionMass (blackPorts d.1) (n-redBit d.1) := by
  have hf : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n} :=
    (measurableSet_forestSize n).preimage hf
  rw [← (portReindex_measurePreserving d.1).map_eq,Measure.map_apply (portReindex d.1).measurable hE,
    convolutionMass,sizeConvolution,Measure.map_apply (measurable_arrayLeafCount _) (measurableSet_singleton _)]
  congr 1
  ext c
  change (redBit d.1 + ∑ j : BlackPort d.1, (portReindex d.1 c j).1.numLeaves) = n ↔
    arrayLeafCount (blackPorts d.1) c = n-redBit d.1
  rw [portReindex_count]
  omega

theorem attach_size_eq_convolution (n : ℕ) (d : RootDecoration) (hn : redBit d.1 ≤ n) :
    attachOrdinaryChildren d {f | forestLeafCount f = n} =
      convolutionMass (blackPorts d.1) (n-redBit d.1) := by
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachOrdinaryChildren,Measure.map_apply hm (measurableSet_forestSize n)]
  exact root_array_size_eq_convolution n d hn

theorem measurable_rootConvolutionMass (n : ℕ) :
    Measurable (fun d : RootDecoration => convolutionMass (blackPorts d.1) (n-redBit d.1)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p =>
    convolutionMass (blackPorts p) (n-redBit p))
  exact measurable_const

theorem rootNormalizer_eq_convolution_integral (n : ℕ) (hn : 2 ≤ n) :
    rootNormalizer n =
      ∫⁻ d : RootDecoration, convolutionMass (blackPorts d.1) (n-redBit d.1) ∂rootDecorationQ := by
  rw [rootNormalizer,finiteForestLaw,Measure.bind_apply (measurableSet_forestSize n)
    measurable_attachOrdinaryChildren.aemeasurable]
  apply lintegral_congr
  intro d
  exact attach_size_eq_convolution n d (by have := redBit_le_one d.1; omega)

end WP.V5.Brownian.BC.Convolution
