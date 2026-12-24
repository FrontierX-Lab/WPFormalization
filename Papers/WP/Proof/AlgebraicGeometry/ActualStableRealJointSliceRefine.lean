import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFitNear

/-! Countably many disjoint measurable pieces on each sheet meeting one disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀





local notation "q" => complexify (WP.dimension g (n + 1))


variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable (x : RealModel (WP.dimension g n))


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


open Metric


variable (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]

structure Refinement where
  piece : ℕ → Set (RealModel 1)
  read : ℕ → RealModel 1 → RealModel 1
  measurable : ∀ m, MeasurableSet (piece m)
  valid : ∀ m, fits hr i j x l S k (piece m) (read m)
  disjoint : Pairwise (Function.onFun Disjoint piece)
  cover : matched hr i j x l S k ⊆ ⋃ m, piece m

theorem has_refinement : Nonempty (Refinement hr i j x l S k) := by
  classical
  let T := (A).active x l
  let G := fun U => ∃ r, fits hr i j x l S k (U ∩ T) r
  have hz : G ∅ := ⟨id,Set.injOn_id _,fun _ h => False.elim h.1⟩
  have hm : ∀ U V, V ⊆ U → G U → G V := by
    rintro U V h ⟨r,hi,hv⟩
    exact ⟨r,hi.mono (Set.inter_subset_inter h (Set.Subset.refl _)),fun _ h' => hv _ ⟨h h'.1,h'.2⟩⟩
  obtain ⟨W,hw,ha,hc,hd⟩ := Collision.FibrePatch.Patch.local_cover hz
    (fun _ h => fits_near hr i j x l S k h) hm
  unfold G at ha
  choose r hr' using ha
  refine ⟨⟨fun m => W m ∩ T,r,fun m => (hw m).inter ((A).measurable_active x l),
    hr',fun _ _ h => (hd h).mono Set.inter_subset_left Set.inter_subset_left,?_⟩⟩
  intro t ht
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hc ht)
  exact Set.mem_iUnion.mpr ⟨m,hm,matched_active hr i j x l S k ht⟩
def refineSlice : Refinement hr i j x l S k :=
  Classical.choice (has_refinement hr i j x l S k)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
