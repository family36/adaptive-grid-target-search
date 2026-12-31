import R0067.ArcsMerge
import R0067.GraphApply
import R0067.Sides
import R0067.Trace

/-!
# Grid embedding of the compressed graph from (3)

Every side or trace adjacency is realized by a simple lattice arc, with
its proper interior disjoint from every vertex and from all other arcs.
The endpoints are distinct since the simple head path has a crossing.
-/

namespace R0067.Compressed

theorem paths {n : ℕ} [Scale n] (hn : 2 ^ 40 ≤ n) {u : Cell n} {p : List (Cell n)}
    (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ []) :
    Nonempty (Plane.Paths (graph
      (fun z : Cell n => (Partition.snake (m n)).symm (block hn z))
      (crossings (block hn) u p))) :=
  paths_of_drawings hn hc hd he (side_drawing hn hc hd he) (trace_drawing hn hc hd he)

end R0067.Compressed

#print axioms R0067.Compressed.paths
