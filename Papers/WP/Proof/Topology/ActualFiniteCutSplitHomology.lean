import Papers.WP.Proof.Geometry.ActualMetricDoubleFold
import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace WP.Topology.RationalHomology

theorem map_injective_of_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (r : C(Y, X)) (h : r.comp f = ContinuousMap.id X) (n : ℕ) :
    Function.Injective (map f n).hom := by
  have hc : map f n ≫ map r n = 𝟙 (group X n) := by rw [← map_comp, h, map_id]
  have hl : Function.LeftInverse (map r n).hom (map f n).hom := by
    intro x
    have hx := congrArg (fun g : group X n ⟶ group X n => g.hom x) hc
    simpa using hx
  exact hl.injective

end WP.Topology.RationalHomology

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking WP.Topology
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "f" => finiteCutEvenPointMap Δ hf F hs hd z hz
local notation "r" => finiteCutEvenRetractionMap Δ hf F hs hd z hz

/-- The SAME actual point inclusion is split injective on every rational singular homology group. -/
theorem finiteCutEvenHomology_injective (n : ℕ) :
    Function.Injective (RationalHomology.map f n).hom :=
  RationalHomology.map_injective_of_section f r
    (finiteCutEvenRetractionMap_comp Δ hf F hs hd z hz) n

/-- Finiteness is inherited through the actual retraction, with H₂ retained. -/
theorem finiteCutHomology_finite (n : ℕ) :
    Module.Finite ℚ (RationalHomology.group (Q).Point n) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  have hS : Module.Finite ℚ (RationalHomology.group (S).Point n) :=
    RationalActualCoreEuler.orbit_finite E (finiteCutEven_finite_area Δ hf F hs hd z hz) n
  let := hS
  exact FiniteDimensional.of_injective (RationalHomology.map f n).hom
    (finiteCutEvenHomology_injective Δ hf F hs hd z hz n)

/-- Actual singular homology vanishes above degree two; no assertion that H₂ vanishes is made. -/
theorem finiteCutHomology_higher_isZero (n : ℕ) :
    CategoryTheory.Limits.IsZero (RationalHomology.group (Q).Point (n + 3)) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  have hS : CategoryTheory.Limits.IsZero (RationalHomology.group (S).Point (n + 3)) :=
    RationalActualCoreEuler.orbit_higher_isZero E
      (finiteCutEven_finite_area Δ hf F hs hd z hz) n
  let := ModuleCat.isZero_iff_subsingleton.mp hS
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => (finiteCutEvenHomology_injective Δ hf F hs hd z hz (n + 3))
    (Subsingleton.elim _ _)⟩

/-- Genuine finite Betti Euler of the original finite-cut quotient, including its actual H₂. -/
def finiteCutBettiEuler : ℤ :=
  letI := finiteCutHomology_finite Δ hf F hs hd z hz 0
  letI := finiteCutHomology_finite Δ hf F hs hd z hz 1
  letI := finiteCutHomology_finite Δ hf F hs hd z hz 2
  (Module.finrank ℚ (RationalHomology.group (Q).Point 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (Q).Point 1) +
    Module.finrank ℚ (RationalHomology.group (Q).Point 2)

/-- The independently constructed complete quotient's actual finite Betti Euler. -/
def finiteCutEvenBettiEuler : ℤ := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact RationalActualCoreEuler.orbitEuler E (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- Empty physical boundary gives a genuine whole isometry with exactly the same inclusion P. -/
def finiteCutEvenEmptyEquiv (hB : B = ∅) : (Q).Point ≃ᵢ (S).Point where
  toEquiv := Equiv.ofBijective P
    ⟨(finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective,
      (finiteCutEven_empty_joint Δ hf F hs hd z hz hB).2.2⟩
  isometry_toFun := finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz

theorem finiteCutEvenEmptyEquiv_forward (hB : B = ∅) :
    ⇑(finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB) = P := rfl

/-- The empty case identifies actual singular homology in every degree. -/
def finiteCutEvenEmptyHomologyIso (hB : B = ∅) (n : ℕ) :
    RationalHomology.group (Q).Point n ≅ RationalHomology.group (S).Point n :=
  RationalHomology.homotopyEquivIso
    (finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB).toHomeomorph.toHomotopyEquiv n

theorem finiteCutEvenEmpty_euler (hB : B = ∅) :
    finiteCutBettiEuler Δ hf F hs hd z hz = finiteCutEvenBettiEuler Δ hf F hs hd z hz := by
  let e := (finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB).toHomeomorph.toHomotopyEquiv
  change (Module.finrank ℚ (RationalHomology.group (Q).Point 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (Q).Point 1) +
    Module.finrank ℚ (RationalHomology.group (Q).Point 2) =
    (Module.finrank ℚ (RationalHomology.group (S).Point 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (S).Point 1) +
    Module.finrank ℚ (RationalHomology.group (S).Point 2)
  rw [RationalHomology.finrank_eq_of_homotopyEquiv e 0,
    RationalHomology.finrank_eq_of_homotopyEquiv e 1,
    RationalHomology.finrank_eq_of_homotopyEquiv e 2]

end WP.Geometry.HyperbolicModel.FiniteCut
