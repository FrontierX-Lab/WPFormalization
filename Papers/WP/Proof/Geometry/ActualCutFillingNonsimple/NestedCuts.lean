import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary

/-! Deleting MORE actual geodesic traces gives contained lift chambers,
contained actual stabilizers and contained literal SL subgroups. The SAME
basepoint and actual finite sets are retained; numeric tags are irrelevant. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise Classical
namespace WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (Delta:Subgroup SL(2,ℝ)) {F E:Finset (Classes.Primitive Delta)}

theorem cutTrace_mono (hFE:F⊆E) : cutTrace Delta F⊆cutTrace Delta E := by
  rintro p ⟨c,hc,hp⟩
  exact ⟨c,hFE hc,hp⟩

theorem cutOpen_antitone (hFE:F⊆E) : cutOpen Delta E⊆cutOpen Delta F :=
  compl_subset_compl.mpr (preimage_mono (cutTrace_mono Delta hFE))

theorem actual_component_mono (hFE:F⊆E) (z:ℍ) :
    cutComponent Delta E z⊆cutComponent Delta F z :=
  connectedComponentIn_mono z (cutOpen_antitone Delta hFE)

theorem actual_stabilizer_mono (hFE:F⊆E) (z:ℍ) (hz:z∈cutOpen Delta E) :
    pieceStabilizer Delta E z≤pieceStabilizer Delta F z := by
  intro g hg
  have hzE:=mem_cutComponent Delta E z hz
  have hgE:g • z∈cutComponent Delta E z:=
    (show (fun x:ℍ=>g • x) '' cutComponent Delta E z=cutComponent Delta E z from hg).subset ⟨z,hzE,rfl⟩
  exact mem_pieceStabilizer_of_point Delta F z g z
    (actual_component_mono Delta hFE z hzE) (actual_component_mono Delta hFE z hgE)

theorem actual_group_mono (hFE:F⊆E) (z:ℍ) (hz:z∈cutOpen Delta E) :
    pieceGroup Delta E z≤pieceGroup Delta F z :=
  Subgroup.map_mono (actual_stabilizer_mono Delta hFE z hz)

theorem actual_domain_mono (hFE:F⊆E) (z:ℍ) : pieceDomain Delta E z⊆pieceDomain Delta F z :=
  closure_mono (actual_component_mono Delta hFE z)

/-- One extra original cut removes precisely its ORIGINAL full trace. -/
theorem cutOpen_insert (c:Classes.Primitive Delta) (F:Finset (Classes.Primitive Delta)) :
    cutOpen Delta (insert c F)=cutOpen Delta F∩(OrbitSurface.projection Delta ⁻¹' Classes.trace Delta c)ᶜ :=by
  classical
  ext x
  change (¬∃d∈insert c F,OrbitSurface.projection Delta x∈Classes.trace Delta d) ↔
    (¬∃d∈F,OrbitSurface.projection Delta x∈Classes.trace Delta d) ∧
      ¬OrbitSurface.projection Delta x∈Classes.trace Delta c
  simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]
  constructor
  · intro hh
    exact ⟨fun hF=>hh (Or.inr hF),fun hc=>hh (Or.inl hc)⟩
  · rintro ⟨hF,hc⟩ hh
    exact hh.elim hc hF

/-- The old and new chambers need not use the same original basepoint. -/
theorem actual_component_mono_at (hFE:F⊆E) (z w:ℍ)
    (hw:w∈cutComponent Delta F z) :
    cutComponent Delta E w⊆cutComponent Delta F z :=by
  rw [cutComponent_eq_of_mem Delta F z w hw]
  exact actual_component_mono Delta hFE w

theorem actual_group_mono_at (hFE:F⊆E) (z w:ℍ)
    (hw:w∈cutComponent Delta F z) (hwE:w∈cutOpen Delta E) :
    pieceGroup Delta E w≤pieceGroup Delta F z :=by
  rintro g ⟨a,ha,rfl⟩
  refine Subgroup.mem_map.mpr ⟨a,?_,rfl⟩
  have hwa:=mem_cutComponent Delta E w hwE
  have haw:a • w∈cutComponent Delta E w:=
    (show (fun x:ℍ=>a • x) '' cutComponent Delta E w=cutComponent Delta E w from ha).subset ⟨w,hwa,rfl⟩
  exact mem_pieceStabilizer_of_point Delta F z a w hw
    (actual_component_mono_at Delta hFE z w hw haw)

/-- Every actual old open chamber contains a point avoiding ANY finite
new geodesic cut: the deleted true lifts have zero Poincare area. -/
theorem exists_chamber_point_off_cut [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F E:Finset (Classes.Primitive Delta)) (z:ℍ) (hz:z∈cutOpen Delta F) :
    ∃w,w∈cutComponent Delta F z ∧ w∈cutOpen Delta E :=by
  by_contra hh
  push Not at hh
  have hs:cutComponent Delta F z⊆upstairsCut Delta E:=by
    intro w hw
    exact not_not.mp (hh w hw)
  exact (cutComponent_open Delta F z).measure_ne_zero
    (μ:=MeasureTheory.volume) ⟨z,mem_cutComponent Delta F z hz⟩
    (MeasureTheory.measure_mono_null hs (upstairsCut_volume_zero Delta E))

end WP.V5.CutFillingNonsimple
