export function multiproof(tree, indices, depth) {
  const siblings = [];
  foldQueried(indices, depth, () => undefined, (level,node) => {
    siblings.push(tree.node(level,node));
  }, () => undefined);
  if (siblings.length > 65535) throw Error('Too many siblings');
  return Buffer.concat([uint(siblings.length,2), ...siblings]);
}
