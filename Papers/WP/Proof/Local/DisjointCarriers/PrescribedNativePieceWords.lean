import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativePieceMarking
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Local.GenuineCutModuli.NativeNamedPhysicalPrimitive
import Papers.WP.Proof.Local.GenuineCutModuli.NativeNamedCuspPrimitive

/-! The original placed reference peripheral words agree with the
physical and cusp primitives of the exact actual native chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.ActualCutFibre WP.V5.Local.NativeCoreDeck
open WP.V5.Stage1.CoherentLift WP.V5.NativeCoordinates
open WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.Axial PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (cut : Fin r → PSLAxis Γ)
  (c : Fin D.components) (z : ℍ)

local notation "K" => orderedCut l.group (prescribedNativeTuple Γ l cut)
local notation "Γ'" => cutSurface Γ l K z
local notation "C" => pieceGroup l.group K z
local notation "R" => (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "p" i:max => (pieceReference W₀ D st c).generator i

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- The exact same original named primitive realizes one full real arclength
translation in its literal placed frame. -/
theorem prescribed_native_physical_piece_word_translates
    (e : Deck (R).val ≃* C)
    (hProj : ∀ a : Deck (R).val, (QuotientGroup.mk (e a : SL(2, ℝ)) : PSL2) =
      q c * (ρ c).val.hom a * (q c)⁻¹)
    (hFrame : ∀ i j, prescribedCuffDeck W₀ D st x ρ i j ^ F.sign i j =
      physicalAxisTranslation (F.frame i j) (x.val i))
    (s : {i : Fin r × Fin 2 // D.edgeVertex i = c}) :
    let a := e (p (s.property ▸ prescribedCuffSlot D s.val.1 s.val.2))
    ∀ t : ℝ, a ^ F.sign s.val.1 s.val.2 • (q c • conjugateAxis (F.frame s.val.1 s.val.2) t) =
      q c • conjugateAxis (F.frame s.val.1 s.val.2) (t + x.val s.val.1) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := s
  intro a
  have hA : (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) =
      q (D.edgeVertex (i,j)) * prescribedCuffDeck W₀ D st x ρ i j * (q (D.edgeVertex (i,j)))⁻¹ :=
    hProj _
  have hZ : (QuotientGroup.mk (a ^ F.sign i j : SL(2, ℝ)) : PSL2) =
      q (D.edgeVertex (i,j)) * physicalAxisTranslation (F.frame i j) (x.val i) *
        (q (D.edgeVertex (i,j)))⁻¹ := by
    let proj : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
    change proj ((a : SL(2, ℝ)) ^ F.sign i j) = _
    rw [map_zpow,show proj (a : SL(2, ℝ)) = _ from hA,← hFrame]
    rcases F.sign_valid i j with h | h
    · simp [h]
    · rw [h]
      simp only [zpow_neg_one,mul_inv_rev,inv_inv]
      group
  intro t
  change (a ^ F.sign i j : SL(2, ℝ)) •
      (q (D.edgeVertex (i,j)) • conjugateAxis (F.frame i j) t : ℍ) =
    q (D.edgeVertex (i,j)) • conjugateAxis (F.frame i j) (t + x.val i)
  rw [← mk_smul,hZ]
  simp only [mul_smul,inv_smul_smul,physicalAxisTranslation,mk_smul,conjugateAxis,diagonal_axis]

/-- At a named physical side the exact original reference word is the
native boundary primitive up to signed conjugacy in the same piece. -/
theorem prescribed_native_physical_piece_word
    (hz : z ∈ cutOpen l.group K)
    (hs : ∀ b ∈ K, Set.InjOn
      (OrbitSurface.projection l.group ∘ (Classes.representative l.group b).axis)
      (Set.Ico 0 (Classes.length l.group b)))
    (hd : ∀ b ∈ K, ∀ d ∈ K, b ≠ d → Disjoint (Classes.trace l.group b) (Classes.trace l.group d))
    (e : Deck (R).val ≃* C)
    (hProj : ∀ a : Deck (R).val, (QuotientGroup.mk (e a : SL(2, ℝ)) : PSL2) =
      q c * (ρ c).val.hom a * (q c)⁻¹)
    (hLen : ∀ i, (cut i).period = x.val i)
    (hFrame : ∀ i j, prescribedCuffDeck W₀ D st x ρ i j ^ F.sign i j =
      physicalAxisTranslation (F.frame i j) (x.val i))
    (s : {i : Fin r × Fin 2 // D.edgeVertex i = c}) (ι : BoundaryCutLift l.group K z)
    (hAxis : axisLift l.group ι.val.1.val ι.val.2 = F.placedAxis q s.val)
    (hClass : ι.val.1.val = κ s.val.1) :
    let a := e (p (s.property ▸ prescribedCuffSlot D s.val.1 s.val.2))
    let b := markedEndDeck l.group K hs hd z hz (.inl (boundaryCutLiftComponent l.group K z ι))
    ∃ d : C, a = d * b * d⁻¹ ∨ a = d * b⁻¹ * d⁻¹ := by
  obtain ⟨⟨i,j⟩,rfl⟩ := s
  intro a b
  let u (t : ℝ) := q (D.edgeVertex (i,j)) • conjugateAxis (F.frame i j) t
  have hu : Isometry u := (isometry_smul ℍ (q (D.edgeVertex (i,j)))).comp
    (isometry_conjugateAxis (F.frame i j))
  have hU : Set.range u = Set.range (fun t => (namedPantsPhysicalAxis l.group K z ι t).val) := by
    change Set.range (fun t => q (D.edgeVertex (i,j)) • conjugateAxis (F.frame i j) t) =
      Set.range (cutLiftAxis l.group ι.val.1.val ι.val.2)
    rw [cutLiftAxis_range,hAxis,placedAxis,← Set.range_comp]
    rfl
  have hx : Classes.length l.group ι.val.1.val = x.val i := by
    rw [hClass,prescribedNativeTuple_length Γ l cut i,hLen]
  have hStep (t : ℝ) : a ^ F.sign i j • u t = u (t + Classes.length l.group ι.val.1.val) := by
    rw [hx]
    exact prescribed_native_physical_piece_word_translates F q Γ l cut (D.edgeVertex (i,j))
      z e hProj hFrame ⟨(i,j),rfl⟩ t
  exact native_named_physical_primitive_signed l.group K z hz hs hd ι u hu hU a
    (F.sign i j) (F.sign_valid i j) hStep

/-- The actual placed original cusp word determines its signed native
cusp representative through its exact ambient marked label. -/
theorem prescribed_native_cusp_piece_word
    (hz : z ∈ cutOpen l.group K)
    (e : Deck (R).val ≃* C)
    (hProj : ∀ a : Deck (R).val, (QuotientGroup.mk (e a : SL(2, ℝ)) : PSL2) =
      q c * (ρ c).val.hom a * (q c)⁻¹)
    (P : PeripheralSystem Γ n)
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j)
    (s : {j : Fin n // D.cuspVertex j = c}) (i : ParabolicCuspClass C)
    (hLabel : finiteCutCuspClassMap l.group K z hz i = peripheralCuspClassEquiv Γ l P s.val) :
    let a := e (p (s.property ▸ prescribedCuspSlot D s.val))
    ∃ d : C, a = d * (cuspClassPrimitive C i).val * d⁻¹ ∨
      a = d * (cuspClassPrimitive C i).val⁻¹ * d⁻¹ := by
  obtain ⟨j,rfl⟩ := s
  intro a
  let b : l.group := ⟨a.val,pieceGroup_le l.group K z a.property⟩
  let w := peripheralPrimitive Γ l P j
  have hB : l.equivalence b = P.generator j := by
    apply Subtype.ext
    rw [← l.projects]
    change (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) = _
    rw [hProj,hP]
    rfl
  have hW : l.equivalence w.val = P.generator j := peripheralLift_project Γ l P j
  have hM : (a : SL(2, ℝ)) = (w.val : SL(2, ℝ)) :=
    congrArg Subtype.val (l.equivalence.injective (hB.trans hW.symm))
  exact native_named_cusp_primitive_signed_of_ambient_matrix l.group K z hz a w i hM hLabel

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
