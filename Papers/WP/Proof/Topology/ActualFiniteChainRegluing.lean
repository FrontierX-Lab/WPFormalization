import Papers.WP.Proof.Topology.ActualNaturalRegluingHomeomorph

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
open Set Metric _root_.Topology Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut OppositeRegluing
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [IsCancelSMul Δ ℍ] in
/-- Subgroup inclusion decreases the actual orbit distance. -/
theorem ambientMap_dist_le (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (p q : OrbitSurface (pieceGroup Δ F z)) :
    dist (ambientMap Δ F z p) (ambientMap Δ F z q) ≤ dist p q := by
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (pieceGroup Δ F z) p
  obtain ⟨y, rfl⟩ := OrbitSurface.projection_surjective (pieceGroup Δ F z) q
  rw [ambientMap_project, ambientMap_project, OrbitSurface.dist_projection,
    OrbitSurface.dist_projection]
  apply (Metric.le_infDist ⟨y, MulAction.mem_orbit_self y⟩).mpr
  rintro _ ⟨γ, rfl⟩
  exact OrbitSurface.orbitDistance_le_translate Δ x y ⟨γ, pieceGroup_le Δ F z γ.property⟩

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

theorem piecePoint_lipschitz (a : Fin (D).components) : LipschitzWith 1 (P a).point := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (ambientMap Δ F (z a) x.val) (ambientMap Δ F (z a) y.val) ≤
    (1 : ℝ) * dist x.val y.val
  simpa only [one_mul] using ambientMap_dist_le Δ F (z a) x.val y.val

/-- Finite proof trees of original within-piece legs and literal opposite-pair zero moves.
Concatenation and reversal do not introduce additional generators. -/
inductive Walk : X → X → ℝ≥0∞ → Prop
  | nil (x : X) : Walk x x 0
  | within (a : Fin (D).components) (u w : (P a).model.surface.Point) :
      Walk ⟨a, u⟩ ⟨a, w⟩ (edist u w)
  | seam {x y : X} : R x y → Walk x y 0
  | append {x y w : X} {r s : ℝ≥0∞} : Walk x y r → Walk y w s → Walk x w (r + s)
  | reverse {x y : X} {r : ℝ≥0∞} : Walk x y r → Walk y x r

/-- The gluing cost is defined independently of every ambient point map. -/
def chainEDist (x y : X) : ℝ≥0∞ := ⨅ r, ⨅ (_ : Walk Δ κ hi hs hd hf β x y r), r

theorem chainEDist_le {x y : X} {r : ℝ≥0∞} (h : Walk Δ κ hi hs hd hf β x y r) :
    chainEDist Δ κ hi hs hd hf β x y ≤ r :=
  iInf_le_of_le r (iInf_le_of_le h le_rfl)

theorem chainEDist_self (x : X) : chainEDist Δ κ hi hs hd hf β x x = 0 :=
  le_antisymm (chainEDist_le Δ κ hi hs hd hf β (Walk.nil x)) bot_le

theorem chainEDist_comm (x y : X) :
    chainEDist Δ κ hi hs hd hf β x y = chainEDist Δ κ hi hs hd hf β y x := by
  apply le_antisymm <;> apply le_iInf₂ <;> intro r h
  · exact chainEDist_le Δ κ hi hs hd hf β (Walk.reverse h)
  · exact chainEDist_le Δ κ hi hs hd hf β (Walk.reverse h)

theorem chainEDist_triangle (x y w : X) :
    chainEDist Δ κ hi hs hd hf β x w ≤
      chainEDist Δ κ hi hs hd hf β x y + chainEDist Δ κ hi hs hd hf β y w := by
  change chainEDist Δ κ hi hs hd hf β x w ≤
    (⨅ r, ⨅ (_ : Walk Δ κ hi hs hd hf β x y r), r) +
      (⨅ s, ⨅ (_ : Walk Δ κ hi hs hd hf β y w s), s)
  rw [ENNReal.iInf_add]
  refine le_iInf fun r => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hr => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hs' => ?_
  exact chainEDist_le Δ κ hi hs hd hf β (Walk.append hr hs')

theorem eqvGen_zero_walk {x y : X} (h : EqvGen R x y) :
    Walk Δ κ hi hs hd hf β x y 0 := by
  induction h with
  | rel u w huw => exact Walk.seam huw
  | refl u => exact Walk.nil u
  | symm _ _ _ ih => exact Walk.reverse ih
  | trans _ _ _ _ _ ih₁ ih₂ => simpa only [add_zero] using Walk.append ih₁ ih₂

theorem chainEDist_eqvGen_zero {x y : X} (h : EqvGen R x y) :
    chainEDist Δ κ hi hs hd hf β x y = 0 :=
  le_antisymm (chainEDist_le Δ κ hi hs hd hf β (eqvGen_zero_walk Δ κ hi hs hd hf β h)) bot_le

theorem chainEDist_representatives {x x' y y' : X} (hx : EqvGen R x x')
    (hy : EqvGen R y y') :
    chainEDist Δ κ hi hs hd hf β x y = chainEDist Δ κ hi hs hd hf β x' y' := by
  have hle (u u' w w' : X) (hu : EqvGen R u u') (hw : EqvGen R w w') :
      chainEDist Δ κ hi hs hd hf β u w ≤ chainEDist Δ κ hi hs hd hf β u' w' := by
    calc
      _ ≤ chainEDist Δ κ hi hs hd hf β u u' + chainEDist Δ κ hi hs hd hf β u' w :=
        chainEDist_triangle Δ κ hi hs hd hf β _ _ _
      _ = chainEDist Δ κ hi hs hd hf β u' w := by
        rw [chainEDist_eqvGen_zero Δ κ hi hs hd hf β hu, zero_add]
      _ ≤ chainEDist Δ κ hi hs hd hf β u' w' + chainEDist Δ κ hi hs hd hf β w' w :=
        chainEDist_triangle Δ κ hi hs hd hf β _ _ _
      _ = _ := by rw [chainEDist_eqvGen_zero Δ κ hi hs hd hf β (EqvGen.symm _ _ hw), add_zero]
  exact le_antisymm (hle _ _ _ _ hx hy)
    (hle _ _ _ _ (EqvGen.symm _ _ hx) (EqvGen.symm _ _ hy))

theorem walk_ambient_lower {x y : X} {r : ℝ≥0∞} (h : Walk Δ κ hi hs hd hf β x y r) :
    edist (p x) (p y) ≤ r := by
  induction h with
  | nil x => simp
  | within a u w =>
    change edist ((P a).point u) ((P a).point w) ≤ edist u w
    simpa only [ENNReal.coe_one, one_mul] using (piecePoint_lipschitz Δ κ hi hs hd hf β a) u w
  | seam h => rw [pairStep_same_ambient Δ κ hi hs hd hf β _ _ h, edist_self]
  | append _ _ ih₁ ih₂ => exact (edist_triangle _ _ _).trans (add_le_add ih₁ ih₂)
  | reverse _ ih => simpa only [edist_comm] using ih

/-- The ambient lower bound is a theorem about the independent chain infimum. -/
theorem ambient_le_chainEDist (x y : X) :
    edist (p x) (p y) ≤ chainEDist Δ κ hi hs hd hf β x y := by
  exact le_iInf₂ fun _ h => walk_ambient_lower Δ κ hi hs hd hf β h

theorem chainEDist_within (a : Fin (D).components) (u w : (P a).model.surface.Point) :
    chainEDist Δ κ hi hs hd hf β ⟨a, u⟩ ⟨a, w⟩ ≤ edist u w :=
  chainEDist_le Δ κ hi hs hd hf β (Walk.within a u w)

end WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing
