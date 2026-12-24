import Papers.WP.Proof.Topology.ActualGeodesicChainSubdivision

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
open Set Metric _root_.Topology Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing

open PrimitiveAxisBridge Axial ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut OppositeRegluing
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Γ" a:max => groupAt Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))
local notation "P" a:max => pieceAt Δ κ hi hs hd hf β a
local notation "X" => Pieces Δ κ hi hs hd hf β
local notation "R" => PairStep Δ κ hi hs hd hf β
local notation "p" => ambientPoint Δ κ hi hs hd hf β

local notation "Y" => Reglued Δ κ hi hs hd hf β
local notation "H" => regluingHomeomorph Δ κ hi hs hd hf β
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

/-- Orbit infima are approximated by actual translates, with no attainment premise. -/
theorem walk_ambient_approx (x y : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β x y r ∧
      r ≤ ENNReal.ofReal (dist (p x) (p y) + ε) := by
  obtain ⟨a, ha⟩ := OrbitSurface.projection_surjective Δ (p x)
  obtain ⟨b, hb⟩ := OrbitSurface.projection_surjective Δ (p y)
  have hlt : Metric.infDist a (MulAction.orbit Δ b) < dist (p x) (p y) + ε := by
    rw [← OrbitSurface.dist_projection, ha, hb]
    exact lt_add_of_pos_right _ hε
  obtain ⟨v, hv, hvlt⟩ := (Metric.infDist_lt_iff ⟨b, MulAction.mem_orbit_self b⟩).mp hlt
  obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp hv
  obtain ⟨r, hr, hrle⟩ := walk_upstairs Δ κ hi hs hd hf β a (γ • b)
  have hxa : p x = p (pointOver Δ κ hi hs hd hf β a) := by rw [pointOver_ambient, ha]
  have hby : p (pointOver Δ κ hi hs hd hf β (γ • b)) = p y := by
    rw [pointOver_ambient, OrbitSurface.projection_smul, hb]
  refine ⟨r, ?_, hrle.trans ?_⟩
  · have h := Walk.append (Walk.append (zero_walk_of_ambient Δ κ hi hs hd hf β hxa) hr)
      (zero_walk_of_ambient Δ κ hi hs hd hf β hby)
    simpa only [zero_add, add_zero] using h
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hvlt.le

/-- Every pair has a finite actual walk; no graph or path hypothesis is supplied. -/
theorem finite_walk (x y : X) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β x y r ∧ r ≠ ⊤ := by
  obtain ⟨r, hr, hle⟩ := walk_ambient_approx Δ κ hi hs hd hf β x y 1 zero_lt_one
  exact ⟨r, hr, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩

theorem chainEDist_ne_top (x y : X) : chainEDist Δ κ hi hs hd hf β x y ≠ ⊤ := by
  obtain ⟨r, hr, hfin⟩ := finite_walk Δ κ hi hs hd hf β x y
  exact ne_top_of_le_ne_top hfin (chainEDist_le Δ κ hi hs hd hf β hr)

/-- The upper bound follows from finite geodesic walks and epsilon orbit witnesses. -/
theorem chainEDist_le_ambient (x y : X) :
    chainEDist Δ κ hi hs hd hf β x y ≤ edist (p x) (p y) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _hfin
  obtain ⟨r, hr, hle⟩ := walk_ambient_approx Δ κ hi hs hd hf β x y ε hε
  apply (chainEDist_le Δ κ hi hs hd hf β hr).trans
  apply hle.trans_eq
  rw [ENNReal.ofReal_add dist_nonneg ε.coe_nonneg, edist_dist, ENNReal.ofReal_coe_nnreal]

/-- Equality is proved after the independent finite-chain construction and both bounds. -/
theorem chainEDist_eq_ambient (x y : X) :
    chainEDist Δ κ hi hs hd hf β x y = edist (p x) (p y) :=
  le_antisymm (chainEDist_le_ambient Δ κ hi hs hd hf β x y)
    (ambient_le_chainEDist Δ κ hi hs hd hf β x y)

theorem chainEDist_zero_iff (x y : X) :
    chainEDist Δ κ hi hs hd hf β x y = 0 ↔ EqvGen R x y := by
  rw [chainEDist_eq_ambient, edist_eq_zero, ambient_fiber_iff]

/-- Descent of the independent chain infimum to the SAME original literal-pair quotient. -/
def quotientChainEDist (x y : Y) : ℝ≥0∞ :=
  Quotient.liftOn₂ x y (chainEDist Δ κ hi hs hd hf β) (by
    intro a b a' b' ha hb
    exact chainEDist_representatives Δ κ hi hs hd hf β ha hb)

theorem quotientChainEDist_mk (x y : X) :
    quotientChainEDist Δ κ hi hs hd hf β (Quotient.mk _ x) (Quotient.mk _ y) =
      chainEDist Δ κ hi hs hd hf β x y := rfl

theorem quotientChainEDist_eq_ambient (x y : Y) :
    quotientChainEDist Δ κ hi hs hd hf β x y = edist (H x) (H y) := by
  induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
      exact chainEDist_eq_ambient Δ κ hi hs hd hf β x y

def quotientChainDist (x y : Y) : ℝ := (quotientChainEDist Δ κ hi hs hd hf β x y).toReal

theorem quotientChainDist_eq_ambient (x y : Y) :
    quotientChainDist Δ κ hi hs hd hf β x y = dist (H x) (H y) := by
  rw [quotientChainDist, quotientChainEDist_eq_ambient, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

abbrev originalQuotientTopology : TopologicalSpace Y := instTopologicalSpaceQuotient

/-- Compatibility is proved against the old literal quotient topology before metric registration. -/
theorem isOpen_iff_chainDist (A : Set Y) :
    IsOpen A ↔ ∀ x ∈ A, ∃ r > 0, ∀ y, quotientChainDist Δ κ hi hs hd hf β x y < r → y ∈ A := by
  constructor
  · intro hA x hx
    have hopen : IsOpen (H '' A) := (H).isOpenMap A hA
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (H x) ⟨x, hx, rfl⟩
    refine ⟨r, hr, ?_⟩
    intro y hy
    have hmem : H y ∈ H '' A := hball (by
      rw [Metric.mem_ball, dist_comm, ← quotientChainDist_eq_ambient]
      exact hy)
    obtain ⟨u, hu, he⟩ := hmem
    exact (H).injective he ▸ hu
  · intro hA
    have hopen : IsOpen (H '' A) := by
      apply Metric.isOpen_iff.mpr
      rintro u ⟨x, hx, rfl⟩
      obtain ⟨r, hr, hball⟩ := hA x hx
      refine ⟨r, hr, ?_⟩
      intro v hv
      obtain ⟨y, rfl⟩ := (H).surjective v
      refine ⟨y, hball y ?_, rfl⟩
      rw [quotientChainDist_eq_ambient, dist_comm]
      exact hv
    have he : H ⁻¹' (H '' A) = A := (H).injective.preimage_image A
    rw [← he]
    exact hopen.preimage (H).continuous

/-- The chain metric has definitionally the OLD quotient topology, never the Sigma topology. -/
instance chainMetric : MetricSpace Y :=
  MetricSpace.ofDistTopology (quotientChainDist Δ κ hi hs hd hf β)
    (fun x => by rw [quotientChainDist_eq_ambient, dist_self])
    (fun x y => by rw [quotientChainDist_eq_ambient, quotientChainDist_eq_ambient, dist_comm])
    (fun x y w => by
      simp only [quotientChainDist_eq_ambient]
      exact dist_triangle _ _ _)
    (isOpen_iff_chainDist Δ κ hi hs hd hf β)
    (fun x y h => (H).injective (dist_eq_zero.mp (by rwa [quotientChainDist_eq_ambient] at h)))

theorem chainMetric_topology :
    (chainMetric Δ κ hi hs hd hf β).toUniformSpace.toTopologicalSpace =
      originalQuotientTopology Δ κ hi hs hd hf β := rfl

theorem chainMetric_dist (x y : Y) : dist x y = quotientChainDist Δ κ hi hs hd hf β x y := rfl

/-- The isometry uses the original natural homeomorphism as its whole underlying equivalence. -/
def regluingIsometry : Y ≃ᵢ (SΔ).surface.Point where
  toEquiv := (H).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y =>
    (quotientChainDist_eq_ambient Δ κ hi hs hd hf β x y).symm

theorem regluingIsometry_toEquiv :
    (regluingIsometry Δ κ hi hs hd hf β).toEquiv = (H).toEquiv := rfl

theorem regluingIsometry_homeomorph :
    (regluingIsometry Δ κ hi hs hd hf β).toHomeomorph = H := by
  ext x
  rfl

theorem regluingIsometry_mk (x : X) :
    regluingIsometry Δ κ hi hs hd hf β (Quotient.mk _ x) = p x := rfl

theorem chainMetric_edist_mk (x y : X) :
    edist (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) x)
      (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) y) =
        chainEDist Δ κ hi hs hd hf β x y := by
  rw [← (regluingIsometry Δ κ hi hs hd hf β).isometry, regluingIsometry_mk,
    regluingIsometry_mk, chainEDist_eq_ambient]

/-- Piece inclusion is globally nonexpanding; outside shortcuts need not preserve distance. -/
theorem piece_inclusion_lipschitz (a : Fin (D).components) :
    LipschitzWith 1 (fun q : (P a).model.surface.Point =>
      Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) (⟨a, q⟩ : X)) := by
  intro u v
  simpa only [chainMetric_edist_mk, ENNReal.coe_one, one_mul] using
    chainEDist_within Δ κ hi hs hd hf β a u v

theorem regluingIsometry_piece (a : Fin (D).components) (q : (P a).model.surface.Point) :
    regluingIsometry Δ κ hi hs hd hf β (Quotient.mk _ ⟨a, q⟩) = (P a).point q := rfl

/-- The original local isometry of each whole piece is retained by its quotient inclusion. -/
theorem piece_inclusion_local_isometry (a : Fin (D).components)
    (q : (P a).model.surface.Point) : ∃ r : ℝ, 0 < r ∧
      WP.External.HyperbolicPacking.IsometryOn
        (fun u : (P a).model.surface.Point =>
          Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) (⟨a, u⟩ : X)) (ball q r) := by
  obtain ⟨r, hr, hi'⟩ := (P a).local_isometry q
  refine ⟨r, hr, ?_⟩
  intro u hu v hv
  calc
    _ = dist ((P a).point u) ((P a).point v) :=
      ((regluingIsometry Δ κ hi hs hd hf β).dist_eq
        (Quotient.mk _ ⟨a, u⟩) (Quotient.mk _ ⟨a, v⟩)).symm
    _ = _ := hi' u hu v hv

theorem regluingIsometry_project (a : Fin (D).components) (x : C a) :
    regluingIsometry Δ κ hi hs hd hf β (Quotient.mk _
      ⟨a, restrictedProjection (Γ a) (C a) x⟩) = OrbitSurface.projection Δ x.val := rfl

theorem regluingIsometry_side (e : Fin k) (j : Fin 2) (t : ℝ) :
    regluingIsometry Δ κ hi hs hd hf β (Quotient.mk _ (side Δ κ hi hs hd hf β e j t)) =
      OrbitSurface.projection Δ ((Classes.representative Δ (κ e)).axis t) :=
  side_ambient_real Δ κ hi hs hd hf β e j t

theorem empty_chainEDist_zero_iff (hk : k = 0) (x y : X) :
    chainEDist Δ κ hi hs hd hf β x y = 0 ↔ x = y :=
  (chainEDist_zero_iff Δ κ hi hs hd hf β x y).trans
    (empty_pairing_eq Δ κ hi hs hd hf β hk x y)

end WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing
