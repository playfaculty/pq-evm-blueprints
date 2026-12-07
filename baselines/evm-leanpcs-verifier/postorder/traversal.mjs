/** Fold just the portion of a complete binary Merkle tree opened at sorted distinct leaves. */
export function foldQueried(indices, depth, leaf, sibling, parent) {
  function visit(height, node, start, end) {
    if (height === 0) return leaf(start);
    const cut = (2 * node + 1) * 2 ** (height - 1);
    let mid = start;
    while (mid < end && indices[mid] < cut) mid++;
    const left = mid > start ? visit(height - 1, 2 * node, start, mid) : undefined;
    const right = mid < end ? visit(height - 1, 2 * node + 1, mid, end) : undefined;
    if (mid === start) return parent(sibling(height - 1, 2 * node), right);
    if (mid === end) return parent(left, sibling(height - 1, 2 * node + 1));
    return parent(left, right);
  }
  return visit(depth, 0, 0, indices.length);
}
