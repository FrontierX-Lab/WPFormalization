import Papers.WP.Proof.Topology.ActualFiniteCutUniformPrimitiveCount

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.CWCount

open PrimitiveAxisBridge ConvexDomain OriginalBD WP.Topology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial.AxisClassification
open WP.Topology.CyclicArcCircle WP.Topology.FiniteActualArcs
open WP.External.HyperbolicPacking WP.External.ShortSurfaceEulerGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- The already constructed native tuple, retained so choosing its CW cannot erase
the original 0/1/2-cell values. Every field is supplied by the normal producer below. -/
structure NativeCoreCWData where
  G : Finset Γ
  halfplanes : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ
  center : klein o ∈ interior (affineRegion halfplanes)
  inDisk : affineRegion halfplanes ⊆ closedBall (0 : ℂ) 1
  frames : MixedIdealIndex halfplanes (klein o) center → SL(2, ℝ)
  shifts : MixedIdealIndex halfplanes (klein o) center → ℝ
  depth : ℝ
  shifts_ne : ∀ i, shifts i ≠ 0
  depth_pos : 0 < depth
  depth_le : depth ≤ finiteCutCoreDepth Δ F z hz
  compact : IsCompact (relativeFiniteCutTruncatedDomain Δ F z hz hf depth)
  disk : closedBall (0 : ℂ) 1 ≃ₜ relativeFiniteCutTruncatedDomain Δ F z hz hf depth
  arcs_mem : ∀ a : MixedBoundaryPiece halfplanes (klein o) center, ∀ t : unitInterval,
    mixedBoundaryArc halfplanes (klein o) center frames shifts depth shifts_ne depth_pos inDisk
      a t ∈
      relativeFiniteCutTruncatedDomain Δ F z hz hf depth
  boundaryCW : CWComplex (range (cutBoundaryMap _ compact.isClosed
    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le)))
  boundaryFinite : (letI := boundaryCW; RelCWComplex.Finite
    (range (cutBoundaryMap _ compact.isClosed
      (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le))))
  boundaryDimension : ∀ n : ℕ, 2 ≤ n → IsEmpty (boundaryCW.cell n)
  vertexBoundary : range (fun a => projectArc _
    (mixedBoundaryArc halfplanes (klein o) center frames shifts depth shifts_ne depth_pos inDisk)
    arcs_mem (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le) a 0) ≃
      boundaryCW.cell 0
  edgeBoundary : range (fun a => projectArc _
    (mixedBoundaryArc halfplanes (klein o) center frames shifts depth shifts_ne depth_pos inDisk)
    arcs_mem (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le) a ''
      Ioo (0 : unitInterval) 1) ≃ boundaryCW.cell 1
  vertexValues : ∀ x, boundaryCW.map 0 (vertexBoundary x) ![] = x.val
  edgeValues : ∀ j, ∀ t : unitInterval, boundaryCW.map 1 (edgeBoundary j) ![2 * (t : ℝ) - 1] =
    projectArc _
      (mixedBoundaryArc halfplanes (klein o) center frames shifts depth shifts_ne depth_pos inDisk)
      arcs_mem (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le)
      j.property.choose t
  characteristic : (Fin 2 → ℝ) → Ke
  characteristic_continuous : ContinuousOn characteristic (closedBall 0 1)
  characteristic_bijective : BijOn characteristic (ball 0 1)
    (range (cutBoundaryMap _ compact.isClosed
      (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le)))ᶜ
  characteristic_boundary : MapsTo characteristic (sphere 0 1)
    (range (cutBoundaryMap _ compact.isClosed
      (relativeTruncatedToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le)))
  characteristic_cover : characteristic '' closedBall 0 1 = univ
  characteristic_original : ∀ x : closedBall (0 : Fin 2 → ℝ) 1,
    characteristic x.val =
      relativeDiskToOriginalCore Δ F z hz hf hs hd depth depth_pos depth_le disk
      (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph.symm x)
  cw : CWComplex (univ : Set Ke)
  finite : (letI := cw; RelCWComplex.Finite (univ : Set Ke))
  two_cell : Nat.card (cw.cell 2) = 1
  dimension_two : ∀ n : ℕ, 3 ≤ n → IsEmpty (cw.cell n)
  vertex : boundaryCW.cell 0 ≃ cw.cell 0
  edge : boundaryCW.cell 1 ≃ cw.cell 1
  face : cw.cell 2
  vertex_inclusion : ∀ i x, cw.map 0 (vertex i) x = boundaryCW.map 0 i x
  edge_inclusion : ∀ i x, cw.map 1 (edge i) x = boundaryCW.map 1 i x
  face_values : ∀ x, cw.map 2 face x = characteristic x

/-- All native fields are constructed from ONE frozen normal Cellular tuple. -/
theorem nativeCoreCWData_nonempty : Nonempty (NativeCoreCWData Δ F z hz hf hs hd) := by
  classical
  obtain ⟨G, _hG, ℓ, hcenter, _hclosure, _hseam, _hphysical, _hn, _hcycle,
    _label, _hlabelInj, _hlabel, _hpoint, hsub, _hcompact, _H, _hH, _htriangle,
    _hfinite, _hpair, _γ, P, q, _Y, _hframe, _hY, δ, _hδp, _hδσ, hδe,
    _hδsmall, _hhigh, _hstrip, _havoid, _hdisj, _hcut, _hcore, _hside, _hboundary,
    _hKfront, _hPfront, _hJordan, _hfill, _p, _hpF, _hpI, _hpchar, _hFiniteLabels,
    _hMateRaw, hA, _hpF0, _a0, _hτ, _b, p', _hp'def, _hp'Sp, _hp'F, _hp'I,
    _hp'Seg, _hp'glue, _hm, _hInvMate, _hNoFixed, _hNorm, _hPhys, _hHoro,
    hqn0, hδ0, hArcA, _hZero, hCW, _harcs⟩ :=
      exists_actual_relative_cellular_euler Δ F z hz hf hs hd 1 zero_lt_one
  obtain ⟨_hEnd, cB, hBfin, hBdim, vB, eB, hV, hE, χ, hχc, hχb, hχs, hχcover,
    hχoriginal, c, hFin, hTwo, hdim, v, e, k, hv, he, _hCounts, hk⟩ := hCW hδe.le
  exact ⟨{
    G := G
    halfplanes := ℓ
    center := hcenter
    inDisk := hsub
    frames := P
    shifts := q
    depth := δ
    shifts_ne := hqn0
    depth_pos := hδ0
    depth_le := hδe.le
    compact := hA
    disk := p'
    arcs_mem := hArcA
    boundaryCW := cB
    boundaryFinite := hBfin
    boundaryDimension := hBdim
    vertexBoundary := vB
    edgeBoundary := eB
    vertexValues := hV
    edgeValues := hE
    characteristic := χ
    characteristic_continuous := hχc
    characteristic_bijective := hχb
    characteristic_boundary := hχs
    characteristic_cover := hχcover
    characteristic_original := hχoriginal
    cw := c
    finite := hFin
    two_cell := hTwo
    dimension_two := hdim
    vertex := v
    edge := e
    face := k
    vertex_inclusion := hv
    edge_inclusion := he
    face_values := hk }⟩

/-- Choice is made only after all actual native geometry fields have been proved. -/
def nativeCoreCWData : NativeCoreCWData Δ F z hz hf hs hd :=
  Classical.choice (nativeCoreCWData_nonempty Δ F z hz hf hs hd)

/-- The original seven-field F on the SAME actual Ke, with the actual Core13 maps. -/
def finiteSurfaceCWModel : FiniteSurfaceCWModel B := by
  let N := nativeCoreCWData Δ F z hz hf hs hd
  letI : CWComplex (univ : Set Ke) := N.cw
  letI : RelCWComplex.Finite (univ : Set Ke) := N.finite
  exact {
    Carrier := Ke
    topology := inferInstance
    hausdorff := inferInstance
    cw := N.cw
    finiteType := inferInstance
    dimension_two := N.dimension_two
    equivalent := finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd }

theorem finiteSurfaceCWModel_carrier :
    (finiteSurfaceCWModel Δ F z hz hf hs hd).Carrier = Ke := rfl

theorem finiteSurfaceCWModel_cw :
    (finiteSurfaceCWModel Δ F z hz hf hs hd).cw = (nativeCoreCWData Δ F z hz hf hs hd).cw := rfl

theorem finiteSurfaceCWModel_equivalent :
    (finiteSurfaceCWModel Δ F z hz hf hs hd).equivalent =
      finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd := rfl

theorem finiteSurfaceCWModel_inclusion (x : Ke) :
    (finiteSurfaceCWModel Δ F z hz hf hs hd).equivalent x = x.val := rfl

/-- No characteristic value of the chosen actual native CW is changed by the F constructor. -/
theorem finiteSurfaceCWModel_map (n : ℕ)
    (i : (nativeCoreCWData Δ F z hz hf hs hd).cw.cell n) (x : Fin n → ℝ) :
    (finiteSurfaceCWModel Δ F z hz hf hs hd).cw.map n i x =
      (nativeCoreCWData Δ F z hz hf hs hd).cw.map n i x := rfl

/-- The selected model's original disk formula remains pointwise exact. -/
theorem finiteSurfaceCWModel_face_original
    (x : closedBall (0 : Fin 2 → ℝ) 1) :
    let N := nativeCoreCWData Δ F z hz hf hs hd
    (finiteSurfaceCWModel Δ F z hz hf hs hd).cw.map 2 N.face x.val =
      relativeDiskToOriginalCore Δ F z hz hf hs hd N.depth N.depth_pos N.depth_le N.disk
        (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph.symm x) := by
  exact (nativeCoreCWData Δ F z hz hf hs hd).face_values x.val |>.trans
    ((nativeCoreCWData Δ F z hz hf hs hd).characteristic_original x)

end WP.Geometry.HyperbolicModel.FiniteCut.CWCount
