import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Target

/-! Small OWN consequences of the UNINHABITED normal dictionary: literal
recorded point/frame and the unchanged original area. No existence supplied. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftRealizationProposal
open Common VertexRoot FirstCut
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

def graftRootFrame (g : GraftedData) : PSL2 := modelFrame (g.mark.2.2.val,0)

lemma graftRootFrame_smul_I (g : GraftedData) : graftRootFrame g • UpperHalfPlane.I=g.mark.2.2.val :=
  modelFrame_smul_I _

def graftRootedHolonomyState {g : GraftedData} (R : GraftDevelopingRealization g) : SubgroupState :=
  frameConjugate (graftRootFrame g) (actualGraftGroup R.atlas R.holonomy).val

lemma GraftDevelopingRealization.root_develops {g : GraftedData} (R : GraftDevelopingRealization g) :
    R.isometry (graftedAreaRoot g R.regular.metric)=
      projection (actualGraftGroup R.atlas R.holonomy) g.mark.2.2.val := by
  rw [graftedAreaRoot,R.onPieces,R.atlas.root_chart,one_smul]

lemma GraftDevelopingRealization.area_mass {g : GraftedData} (R : GraftDevelopingRealization g) :
    WP.V5.Local.Representation.area (actualGraftGroup R.atlas R.holonomy) Set.univ=
      graftedArea g R.regular.metric Set.univ := by
  rw [←R.area_preserving.map_eq,Measure.map_apply R.area_preserving.measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- OWN area consequence of the literal carrier, NOT a supplied prior field.
No root-cell/source law hypothesis is needed for this countable sum fact. -/
lemma actual_infinite_graft_area (d : InfiniteStarSeed) (R : GraftRegularGluing (infiniteGraftedData d)) :
    graftedArea (infiniteGraftedData d) R.metric Set.univ=∞ := by
  classical
  let w := halfSpineGeometry d.2.2.2.2
  let f : ℕ → RealChildVertex (infiniteChildCode d.2.2.2.2) :=
    fun k => ⟨spineVertex w k,by intro he;cases he⟩
  have hf : Function.Injective f := by
    intro i j he
    exact spineVertex_injective w (congrArg Subtype.val he)
  have hI : (infiniteGraftedData d).children d.2.2.1=infiniteChildCode d.2.2.2.2 := by
    simp only [infiniteGraftedData,↓reduceDIte]
  have hInf : Infinite (RealChildVertex ((infiniteGraftedData d).children d.2.2.1)) := by
    rw [hI]
    exact Infinite.of_injective f hf
  let _ := hInf
  let inj : RealChildVertex ((infiniteGraftedData d).children d.2.2.1) → GraftVertex (infiniteGraftedData d) :=
    fun v => Sum.inr ⟨d.2.2.1,v⟩
  have hinj : Function.Injective inj := by
    intro a b he
    exact sigma_mk_injective (β := fun j : BlackPort d.1 => RealChildVertex ((infiniteGraftedData d).children j)) (Sum.inr.inj he)
  let _ : Infinite (GraftVertex (infiniteGraftedData d)) := Infinite.of_injective inj hinj
  rw [graftedArea,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply (R.pieces_continuous _).measurable MeasurableSet.univ,
    Set.preimage_univ,triangleArea_mass]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))

lemma actual_infinite_graft_not_cofinite (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d)) :
    ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) := by
  intro hc
  exact hc.2 (R.area_mass.trans (actual_infinite_graft_area d R.regular))

end WP.V5.Brownian.BC.GraftRealizationProposal
