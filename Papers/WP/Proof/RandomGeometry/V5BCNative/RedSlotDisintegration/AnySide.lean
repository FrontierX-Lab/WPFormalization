import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlotDisintegration.AllRedLaw

/-! The full native angular law as a literal no-red part plus canonical
incoming-red angular cells and independent uniform red-slot rerooting.
This is an OWN measure identity; no finite forest/Palm law is postulated. -/
noncomputable section
namespace WP.V5.Brownian.BC.RedSlotDisintegration
open Common VertexRoot CyclicReroot RedSlots MeasureTheory Set
open scoped ENNReal

def noRedAngular : Measure RootBlobSeed := rootPatchMeasure.restrict {d | redBit d.1=0}

def allRedAngularForward : Measure RootBlobSeed :=
  Measure.sum (fun K : ℕ => ((K+1 : ℕ) : ℝ≥0∞) • authorRedAngular K)

theorem actual_all_red_forward : allRedAngularForward=rootPatchMeasure.restrict {d | redBit d.1=1} := by
  have he : {d : RootBlobSeed | redBit d.1=1}=⋃ K : ℕ,redDegreeSet K := by
    ext d
    simp only [mem_ofPred_eq,mem_iUnion,redDegreeSet]
    constructor
    · intro hred;exact ⟨blackPorts d.1,rfl,hred⟩
    · rintro ⟨_,_,hred⟩;exact hred
  unfold allRedAngularForward
  simp_rw [actual_unweighted_red_slots]
  ext A hA
  rw [he,Measure.restrict_iUnion_apply (fun K L hKL => by
    exact Set.disjoint_left.mpr (fun _ hK hL => hKL (hK.1.symm.trans hL.1))) measurableSet_redDegreeSet hA,Measure.sum_apply _ hA]

/-- Raw forward angular recipe. Native K, redBit, xi/q factors and the
actual angle maps remain literal; no scalar probability model is supplied. -/
def forwardAnySideAngular : Measure RootBlobSeed := noRedAngular+allRedAngularForward

theorem actual_forward_anyside_angular : forwardAnySideAngular=rootPatchMeasure := by
  rw [forwardAnySideAngular,noRedAngular,actual_all_red_forward]
  have hs : MeasurableSet {d : RootBlobSeed | redBit d.1=0} :=
    measurableSet_shapeEvent (fun p => redBit p=0)
  have he : {d : RootBlobSeed | redBit d.1=1}={d : RootBlobSeed | redBit d.1=0}ᶜ := by
    ext d
    have h := redBit_le_one d.1
    simp only [mem_ofPred_eq,mem_compl_iff]
    omega
  rw [he]
  exact Measure.restrict_add_restrict_compl hs

def forwardBiasedAngular : Measure RootBlobSeed :=
  forwardAnySideAngular.withDensity (fun d => ENNReal.ofReal (rootBias d.1))

def forwardAnySideQ : Measure RootBlobSeed :=
  (forwardBiasedAngular univ)⁻¹ • forwardBiasedAngular

/-- The SAME bounded root bias can now be applied to the exact full
angular recipe, including epsilon0. No q probability or limit is a premise. -/
theorem actual_forward_rootPatchQ : forwardAnySideQ=rootPatchQ := by
  rw [forwardAnySideQ,forwardBiasedAngular,actual_forward_anyside_angular,rootPatchQ,biasedRootPatchMeasure]

end WP.V5.Brownian.BC.RedSlotDisintegration
