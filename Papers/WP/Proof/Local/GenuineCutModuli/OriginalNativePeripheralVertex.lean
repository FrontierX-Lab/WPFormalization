import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedCuspVertex

/-! A fixed actual primitive parabolic assigns a cut chamber to its
original cusp label, including any choice of ambient based lift. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup)
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut (original_cuspVertex_of_mem_pieceGroup factoryVertex orderedCut)
open WP.Geometry.HyperbolicCusps

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (a : Fin m → PSLAxis Γ)
local notation "U" => orderedCut l.group (prescribedNativeTuple Γ l a)
local notation "D" => originalNativeCutDownstairsVertexEquiv Γ l a

/-- A true primitive fixing this exact lifted chamber assigns its downstairs
native vertex to the actual original cusp label. -/
theorem original_native_cusp_vertex_of_fixed_word (p : primitiveParabolics l.group)
    (c : Vertex Γ a) (h : componentAction Γ a (l.equivalence p.val) c = c) :
    (D) (cuspVertex l.group U (Quotient.mk (parabolicCuspSetoid l.group) p)) =
      downstairsComponent Γ a c := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ a c
  let hz' := (prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1
  let g : componentStabilizer Γ a c := ⟨l.equivalence p.val,h⟩
  let d := (originalNativePieceStabilizerEquiv Γ l a c z hz).symm g
  have hd : d.val = (p.val : SL(2,ℝ)) :=
    congrArg Subtype.val (l.equivalence.symm_apply_apply p.val)
  rw [original_cuspVertex_of_mem_pieceGroup l.group U z hz' p (hd ▸ d.property)]
  exact originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l a c z hz

/-- An arbitrary based word in the same signed primitive class yields the
same downstairs cusp vertex, even if its lifted chamber uses another deck
representative. -/
theorem original_native_cusp_vertex_of_signed_fixed_word (hSimple : IsSimpleCut Γ a)
    (p : primitiveParabolics l.group) (c : Vertex Γ a) (e : Deck Γ)
    (hWord : pslConjugateOrInverse (l.equivalence p.val) e)
    (hFixed : componentAction Γ a e c = c) :
    (D) (cuspVertex l.group U (Quotient.mk (parabolicCuspSetoid l.group) p)) =
      downstairsComponent Γ a c := by
  let u := l.equivalence p.val
  obtain ⟨d,h | h⟩ := hWord
  · let c' := d⁻¹ • c
    have hc' : componentAction Γ a u c' = c' := by
      change u • (d⁻¹ • c) = d⁻¹ • c
      have he : u*d⁻¹ = d⁻¹*e := by dsimp only [u]; rw [h]; group
      change e • c = c at hFixed
      rw [←mul_smul,he,mul_smul,hFixed]
    rw [original_native_cusp_vertex_of_fixed_word Γ l a p c' hc']
    exact (Classical.downstairs_component_orbit Γ a hSimple c' c).mpr ⟨d,smul_inv_smul d c⟩
  · let c' := d⁻¹ • c
    have hc' : componentAction Γ a u c' = c' := by
      change u • (d⁻¹ • c) = d⁻¹ • c
      have he : u*d⁻¹ = d⁻¹*e⁻¹ := by dsimp only [u]; rw [h]; group
      have hInv : e⁻¹ • c = c := by
        change e • c = c at hFixed
        rw [←hFixed,inv_smul_smul,hFixed]
      rw [←mul_smul,he,mul_smul,hInv]
    rw [original_native_cusp_vertex_of_fixed_word Γ l a p c' hc']
    exact (Classical.downstairs_component_orbit Γ a hSimple c' c).mpr ⟨d,smul_inv_smul d c⟩

end WP.V5.Local.CutTree
